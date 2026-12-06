use crate::search::*;
use crate::core::*;
use crate::memory::*;
use crate::stats::*;
use rayon::prelude::*;
use std::sync::atomic::{Ordering, AtomicUsize, AtomicBool};
use std::sync::Arc;
// use std::time::{Duration, Instant};
use crate::independence::{split, Component};

/// The number of Rayon jobs yet to be completed.
pub static NUM_JOBS: AtomicUsize = AtomicUsize::new(0);

struct Frame {
    domain: Vec<(Assignment, Vec<Box<dyn Constraint>>, AssignmentInfo)>,
    total_weight: f64,
    stats: SearchInfo,
    component: Component,
    fuel: f64,
    extra_entropy: f64,
    parent: Option<W<Frame>>,
    unknown: bool,

    /// The owned children frames. This is `None` if the current frame is
    /// unassigned.
    children: Option<Vec<S<Frame>>>
}

pub struct Prover {
    pub meta: S<Meta>,
    /// The root of the frame tree.
    root: S<Frame>,
    /// The frame whose subtree is searched: `frames` holds the leaves under it.
    search_root: W<Frame>,
    /// Cleared to stop the search, from outside or by a solution.
    pub run: Arc<Run>,
    size: usize,
    frames: Vec<W<Frame>>,
    decl: W<Decl>,
    _owned_linked: Vec<S<Linked>>
}

impl Frame {
    fn new(component: Component, parent: Option<W<Frame>>) -> Self {
        Frame { total_weight: 0.0, component, fuel: 0.0, extra_entropy: 0.0, parent, domain: Vec::new(), stats: SearchInfo::new_frame(), children: None, unknown: false }
    }

    fn initialize(&mut self, fuel: f64, extra_entropy: f64) {
        self.component.next.meta.borrow_mut().had_rigid_equation = self.component.next.has_rigid_equation;
        self.fuel = fuel;
        self.extra_entropy = extra_entropy;
    }

    fn compute_domain(&mut self) {
        let mut domain = Vec::new();
        let mut total_weight = 0.0;
        for (db, linked) in self.component.next.meta.borrow().gamma.iter_unify(
            self.component.next.meta.borrow().typ.as_ref().unwrap().0.clone()) {
            let attempt = test(db, linked, self.component.next.meta.clone());
            if let Some(Some(result)) = attempt {
                total_weight += result.2.weight();
                domain.push(result);
            }
        }
        domain.reverse();
        self.total_weight = total_weight;
        self.domain = domain;
    }

    fn prune(&self) -> bool {
        return self.fuel < self.component.meta_entropy + self.extra_entropy;
    }

    /// Adds new statistics information to the original `bin` of this metavariable.
    pub fn log(&self) {
        META_CONTROL.with_data_mut(|map| 
            map.entry(self.component.next.bin).or_insert_with(MetaStats::new).accumulate(self.component.meta_entropy, &self.stats, self.unknown));
    }
}

impl Prover {
    /// Creates a new Prover for the specified `Decl`.
    pub fn new(decl: W<Decl>, run: Arc<Run>) -> Self {
        let gamma = decl.borrow().typ.as_ref().unwrap().borrow().gamma.clone();
        let entry = &gamma.linked.as_ref().unwrap().borrow().node.entry;
        let node = Node {
            entry: Entry { params_id: entry.params_id, lets_id: entry.lets_id, subst: None,
                context: Some(Type(decl.clone(), gamma.clone()))},
            bindings: gamma.linked.as_ref().unwrap().borrow().node.bindings.clone()
        };
        let mut owned_linked = Vec::new();
        let es = ES::new().append(node, &mut owned_linked);
        let ty = Type(decl.clone(), es);
        let meta = S::new(Meta::new(ty));

        let root = S::new(Frame::new(Component {
            unassigned: vec![meta.downgrade()], next: MetaInfo::new(meta.downgrade()), meta_entropy: 0.0,
        }, None));

        Prover {
            frames: vec![root.downgrade()],
            search_root: root.downgrade(),
            root, size: 0, run,
            meta, decl, _owned_linked: owned_linked
        }
    }

    fn assign(&mut self, mut frame: W<Frame>, element: (Assignment, Vec<Box<dyn Constraint>>, AssignmentInfo)) -> Vec<S<Frame>> {
        let (assn, constraints, info) = element;
        let mut unassigned = frame.borrow().component.unassigned.clone();
        unassigned.retain(|m| *m != frame.borrow().component.next.meta);
        unassigned.extend(assn.args.iter().map(|x| x.downgrade()));
        let fuel =  frame.borrow().fuel * (info.weight() / frame.borrow().total_weight);
        let extra_entropy =  frame.borrow().extra_entropy;
        frame.borrow_mut().component.next.meta.borrow_mut().assign(assn, constraints);

        let components = split(&unassigned);
        let sum: f64 = components.iter().map(|p| p.meta_entropy).sum();

        let mut children = Vec::new();
        for component in components {
            let entropy = extra_entropy + sum - component.meta_entropy;
            let mut child_frame = Frame::new(component, Some(frame.clone()));
            child_frame.initialize(fuel, entropy);
            let child = S::new(child_frame);
            children.push(child);
        }
        return children;
    }

    /// Apply a user choice while keeping the frame tree consistent.
    pub fn refine(&mut self, meta: W<Meta>, head: DeBruijnIndex) -> bool {
        let Some(i) = self.frames.iter().position(|f| f.borrow().component.unassigned.contains(&meta)) else { return false; };
        let mut frame = self.frames[i].clone();
        frame.borrow_mut().component.next = MetaInfo::new(meta);
        frame.borrow_mut().initialize(1e4, 0.0);
        let Some(j) = frame.borrow().domain.iter().position(|e| e.0.head.0.0 == head.0.0 && e.0.head.1 == head.1) else { return false; };
        let element = frame.borrow_mut().domain.remove(j);
        let mut children = self.assign(frame.clone(), element);
        self.frames.swap_remove(i);
        for child in children.iter_mut() {
            child.borrow_mut().compute_domain();
            self.frames.push(child.downgrade());
        }
        frame.borrow_mut().children = Some(children);
        self.size += 1;
        true
    }

    pub fn complete(&mut self, next_root: W<Meta>) -> bool {
        if next_root.borrow().assignment.is_some() { return true }

        let Some(idx) = self.frames.iter().position(|f| f.borrow().component.unassigned.contains(&next_root)) else { return false };
        let mut orig = self.frames[idx].clone();
        orig.borrow_mut().component.next = MetaInfo::new(next_root.clone());
        orig.borrow_mut().initialize(1e4, 0.0);

        let component = Component { unassigned: vec![next_root.clone()], next: MetaInfo::new(next_root.clone()), meta_entropy: 0.0 };
        let frame = S::new(Frame::new(component, None));
        let saved_root = std::mem::replace(&mut self.search_root, frame.downgrade());
        let saved_frames = std::mem::replace(&mut self.frames, vec![frame.downgrade()]);
        let saved_limit = LIMIT.load(Ordering::Acquire);
        LIMIT.store(10_000_000, Ordering::Release);

        let solved = AtomicBool::new(false);
        self.prove(&|_| solved.store(true, Ordering::Relaxed), false);

        LIMIT.store(saved_limit, Ordering::Release);
        self.search_root = saved_root;
        self.frames = saved_frames;
        let solved = solved.into_inner();

        if solved {
            let mut siblings = orig.borrow().component.unassigned.clone();
            siblings.retain(|m| *m != next_root);
            let fuel = orig.borrow().fuel;
            let extra = orig.borrow().extra_entropy;
            let components = split(&siblings);
            let sum: f64 = components.iter().map(|p| p.meta_entropy).sum();
            let mut children = Vec::new();
            self.frames.remove(idx);
            for component in components {
                let entropy = extra + sum - component.meta_entropy;
                let mut child = Frame::new(component, Some(orig.clone()));
                child.initialize(fuel, entropy);
                child.compute_domain();
                let child = S::new(child);
                self.frames.push(child.downgrade());
                children.push(child);
            }
            orig.clone().borrow_mut().children = Some(children);
            self.size += 1;
        }
        solved
    }

    /// Gets the current (partial) term of the prover.
    pub fn get_term(&self) -> Term {
        Term { base: self.meta.downgrade(), es: self.meta.borrow().gamma.clone() }
    }

    /// Start proof search, with a callback for the solution.
    pub fn prove<F>(&mut self, callback: &F, verbose: bool) -> (DFSResult, u32) where F: Fn(Term) {
        reset();
        self.run.flag.store(true, Ordering::Relaxed);
        let mut depth = 1e4;
        let previous_steps = 0;
        let mut acc = DFSResult { unknown_count: 0, steps: 0, entropy: 1.0, solution_count: 0, attempts: 0, branching: 0 };
        // Iterative deepening. 
        while self.run.get() {
            let max_size = ((depth as f32).ln_1p()*4.0) as usize;
            if verbose { println!("entropy (log): {}", (depth as f32).ln_1p()); }
            // self.search_root.borrow_mut().fuel = depth;
            self.search_root.borrow_mut().initialize(depth, 0.0);
            self.search_root.borrow_mut().compute_domain();
            if self.dfs(max_size) { callback(self.get_term()); }

            // if verbose { println!("ratio: {}", result.steps as f32 / previous_steps as f32); }

            // previous_steps = result.steps;
            depth *= 3.0;

            // Update the global statistics maps.
            META_MAP.store(Arc::new(META_CONTROL.probe_tls()));
            ASSIGNMENT_MAP.store(Arc::new(ASSIGNMENT_CONTROL.probe_tls()));
        }
        acc.steps = STEP_COUNT.load(Ordering::Relaxed);
        (acc, previous_steps)
    }

    fn backtrack(&mut self, mut parent: W<Frame>) {
        // Post-condition:
        // 1) All frames with frame.parent as an ancestor are unassigned and dropped
        // 2) frame.parent is unassigned and added back to self.frames
        let frame = parent.borrow_mut();
        if let Some(children) = &frame.children {
            for child in children {
                self.backtrack(child.downgrade());
                child.downgrade().borrow_mut().component.next.meta.borrow_mut().stats
                    .add_branch(&child.downgrade().borrow().stats);

                // By our post-condition, child will now be unassigned and added to
                // self.frames, so we should remove it from self.frames. We
                // could do away with this (except for the leaf nodes) by making
                // a backtrack_helper function that strictly does unassigning
                // and only add back to self.frames in the main backtrack
                // function. However, one main assumption is that self.frames is
                // usually very small, so this isn't too pressing.
                if let Some(i) = self.frames.iter().position(|f| f.points_to(child)) {
                    self.frames.swap_remove(i);
                }
            }

            let stats = frame.component.next.meta.borrow_mut().unassign();
            frame.stats.add_branch(&stats);
            frame.children = None;
            self.frames.push(parent);
            self.size -= 1;
        }
    }

    fn parallelize(&self, frame: &Frame) -> bool {
        // return false;
        return NUM_JOBS.load(Ordering::Relaxed) < 100 && frame.domain.len() > 2 &&
            frame.fuel/1000000.0 < frame.component.meta_entropy + frame.extra_entropy;
    }

    /// Search each element of `frame`'s domain in its own prover, and replay the first solution.
    fn parallelize_frame(&mut self, mut frame: W<Frame>, max_size: usize) -> bool {
        // A solution clears `run`, which stops the other provers.
        let run = Run::new(Some(self.run.clone()));
        let mut provers = Vec::new();
        while let Some(element) = frame.clone().borrow_mut().domain.pop() {
            let children = self.assign(frame.clone(), element);
            if children.iter().any(|x| x.borrow().prune()) {
                let stats = frame.borrow_mut().component.next.meta.borrow_mut().unassign();
                frame.borrow_mut().stats.add_branch(&stats);
                frame.borrow_mut().unknown = true;
                continue;
            }

            frame.borrow_mut().children = Some(children);
            provers.push(self.fork(&frame, run.clone()));
            frame.borrow_mut().children = None;
            frame.borrow_mut().component.next.meta.borrow_mut().unassign();
        }

        NUM_JOBS.fetch_add(provers.len(), Ordering::Relaxed);
        let winner = provers.par_iter_mut().position_first(|prover| prover.dfs(max_size));
        NUM_JOBS.fetch_sub(provers.len(), Ordering::Relaxed);

        for prover in &provers {
            frame.borrow_mut().unknown |= prover.search_root.borrow().unknown;
            frame.borrow_mut().stats.add_branch(&prover.search_root.borrow().stats);
        }
        let Some(winner) = winner else { return false };
        self.replay(frame, provers[winner].search_root.clone(), None);
        true
    }


    //Selecting component based on margin = fuel - (component.meta_entropy + extra_entropy)
    fn select_frame(&self) -> usize {
        for (i, frame) in self.frames.iter().enumerate() {
            if frame.borrow().component.next.has_rigid_equation { return i; }
        }

        let mut best = 0;
        let mut best_margin = f64::INFINITY;
        for (i, frame) in self.frames.iter().enumerate() {
            let frame = frame.borrow();
            let margin = frame.fuel - (frame.component.meta_entropy + frame.extra_entropy);
            if margin < best_margin {
                best_margin = margin;
                best = i;
            }
        }
        best
    }

    /// Search under `search_root`. A solution clears the flag of `run` and returns true.
    fn dfs(&mut self, max_size: usize) -> bool {
        while self.run.get() {
            if STEP_COUNT.fetch_add(1, Ordering::Relaxed) >= LIMIT.load(Ordering::Relaxed) {
                self.run.flag.store(false, Ordering::Relaxed);
                break
            }
            // TODO statistics accumulation on finished assignment and finished metavariable (attempt?)
            if self.frames.is_empty() { self.run.flag.store(false, Ordering::Relaxed); return true }
            let mut frame = self.frames.swap_remove(self.select_frame());

            if self.size < max_size {
                // Root-only (basic): if frame.points_to(&self.root) && self.parallelize(frame.borrow()) {
                if self.parallelize(frame.borrow()) {
                    if self.parallelize_frame(frame.clone(), max_size) { continue }
                } else if let Some(element) = frame.borrow_mut().domain.pop() {
                    let mut children = self.assign(frame.clone(), element);
                    if children.iter().any(|x| x.borrow().prune()) {
                        let stats = frame.borrow_mut().component.next.meta.borrow_mut().unassign();
                        frame.borrow_mut().stats.add_branch(&stats);
                        frame.borrow_mut().unknown = true;
                        self.frames.push(frame);
                    } else {
                        self.size += 1;
                        for child in children.iter_mut() {
                            child.borrow_mut().compute_domain();
                            self.frames.push(child.downgrade());
                        }
                        frame.borrow_mut().children = Some(children);
                    }
                    continue;
                }
            } else {
                frame.borrow_mut().unknown = true;
            }

            if frame == self.search_root {
                self.frames.push(frame); // last iteration adds the frame back.
                return false
            }
            frame.borrow().log();
            let mut parent = frame.borrow().parent.clone().unwrap();
            parent.borrow_mut().unknown |= frame.borrow().unknown;
            self.backtrack(parent);
        }
        // Interrupted: the search under `search_root` is incomplete.
        self.search_root.borrow_mut().unknown = true;
        self.backtrack(self.search_root.clone());
        false
    }
}

unsafe impl Send for Prover {}
unsafe impl Sync for Prover {}


impl Prover {
    /// Rebuild the subtree of `orig_frame` on `new_frame`. `search_root` is the original
    /// frame whose copy becomes `self.search_root`, or `None` once inside it: only the
    /// leaves inside join `self.frames`.
    fn replay(&mut self, mut new_frame: W<Frame>, orig_frame: W<Frame>, mut search_root: Option<&W<Frame>>) {
        if search_root == Some(&orig_frame) {
            self.search_root = new_frame.clone();
            search_root = None;
        }
        // Components list their metavariables in the same order in both trees.
        let orig_meta = orig_frame.borrow().component.next.meta.clone();
        let i = orig_frame.borrow().component.unassigned.iter().position(|m| *m == orig_meta).unwrap();
        let meta = new_frame.borrow().component.unassigned[i].clone();
        new_frame.borrow_mut().component.next = MetaInfo::new(meta.clone());
        new_frame.borrow_mut().initialize(orig_frame.borrow().fuel, orig_frame.borrow().extra_entropy);
        new_frame.borrow_mut().total_weight = orig_frame.borrow().total_weight;

        // An unassigned frame is a frontier leaf: nothing to replay.
        let Some(orig_children) = &orig_frame.borrow().children else {
            if search_root.is_none() {
                new_frame.borrow_mut().compute_domain();
                self.frames.push(new_frame);
            }
            return
        };

        // Reconstruct the element this frame assigned, on the fresh metavariable.
        let db: DeBruijnIndex = orig_meta.borrow().assignment.as_ref().unwrap().head.clone();
        let linked = meta.borrow().gamma.sub_es(db.0).linked.unwrap();
        let element = test(db, linked, meta).unwrap().unwrap();

        // Replay the assignment: `split` yields the child frames in the original order.
        let children = self.assign(new_frame.clone(), element);
        for (child, orig_child) in children.iter().zip(orig_children) {
            self.replay(child.downgrade(), orig_child.downgrade(), search_root);
        }
        new_frame.borrow_mut().children = Some(children);
        self.size += 1;
    }

    /// A copy on fresh memory that searches under the copy of `search_root`.
    fn fork(&self, search_root: &W<Frame>, run: Arc<Run>) -> Self {
        let mut prover = Self::new(self.decl.clone(), run);
        prover.frames.clear();
        prover.replay(prover.root.downgrade(), self.root.downgrade(), Some(search_root));
        prover
    }
}

impl Clone for Prover {
    fn clone(&self) -> Self {
        self.fork(&self.search_root, self.run.clone())
    }
}
