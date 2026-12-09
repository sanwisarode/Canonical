use crate::ir::*;
use axum::{
    extract::State,
    response::{Html, IntoResponse},
    routing::{get, post},
    Json, Router,
};
use canonical_core::core::*;
use canonical_core::memory::*;
use canonical_core::prover::Prover;
use canonical_core::search::*;
use canonical_core::stats::MetaInfo;
use serde::Deserialize;
use serde_json::json;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::time::Duration;
use std::{mem, thread};

/// HTML for the refinement interface.
const HTML: &str = include_str!("../static/index.html");

/// The maximum number of forced moves that can be made on the user's behalf at one time.
const AUTOFILL_LIMIT: u32 = 30;

/// The global state of the backend.
pub static GLOBAL_STATE: OnceLock<Arc<Mutex<AppState>>> = OnceLock::new();

fn lock(state: &Arc<Mutex<AppState>>) -> MutexGuard<'_, AppState> {
    state.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// When there is no server running, start an Axum server with the given AppState.
pub async fn start_server(state: AppState) {
    let state = Arc::new(Mutex::new(state));

    let app = Router::new()
        .route("/", get(index))
        .route("/assign", post(assign))
        .route("/undo", post(undo))
        .route("/redo", post(redo))
        .route("/reset", post(reset))
        .route("/term", post(term))
        .route("/canonical", post(canonical))
        .route("/canonical1", post(canonical1))
        .route("/set", post(set))
        .with_state(state.clone());

    let _ = GLOBAL_STATE.set(state);

    let listener = tokio::net::TcpListener::bind("0.0.0.0:3000").await.unwrap();
    axum::serve(listener, app).await.unwrap();
}

/// Internal state for the Axum webserver.
pub struct AppState {
    /// The prover for the term currently being displayed.
    pub current: Prover,
    /// The undo stack.
    pub undo: Vec<Prover>,
    /// The redo stack.
    pub redo: Vec<Prover>,
    /// Whether to automatically make forced moves. 
    pub autofill: bool,
    pub constraints: bool,

    // For ownership purposes.
    pub _owned_decl: S<Decl>
}

/// Sent from JS to represent an assignment.
#[derive(Deserialize, Debug)]
struct Assign {
    /// Hashcode of the metavariable to assign.
    meta_id: usize,
    // DeBruijnIndex
    debruijn: u32,
    index: usize,
    def: bool
}

/// Data structure sent when Solve1 is pressed.
#[derive(Deserialize)]
struct Solve1 {
    /// Hashcode of the metavariable to be solved.
    meta_id: usize
}

/// Retrieve the HTML file.
async fn index() -> impl IntoResponse {
    Html(HTML)
}

/// Get the current term as HTML, the next metavariable, and the metavariables of each component.
async fn term(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let state = lock(&state);
    let meta = state.current.meta.downgrade();
    let mut owned_linked = Vec::new();
    let term = IRSpine::from_body::<false>(Term { base: meta.clone(), es: meta.borrow().gamma.clone() }.whnf::<false, ()>(&mut owned_linked, &mut (), false), true);

    let id = |meta: &W<Meta>| (meta.borrow() as *const Meta as usize).to_string();
    let leaves = &state.current.leaves;
    let next = leaves.first().map(|f| id(&f.borrow().component.next.meta));
    let components: Vec<Vec<String>> = leaves.iter().map(|f| f.borrow().component.unassigned.iter().map(id).collect()).collect();

    return Json(json!({
        "html": term.to_string(),
        "next": next,
        "components": components,
        "undo": !state.undo.is_empty(),
        "redo": !state.redo.is_empty(),
        "autofill": state.autofill,
        "constraints": state.constraints
    }));
}

/// Perform the assignment on the prover in the state. 
async fn assign(
    State(state): State<Arc<Mutex<AppState>>>,
    Json(assign): Json<Assign>,
) -> Json<serde_json::Value> {
    let mut state = lock(&state);

    let index = if assign.def {
        Index::Let(assign.index)
    } else {
        Index::Param(assign.index)
    };
    let mut db = DeBruijnIndex(DeBruijn(assign.debruijn), index);

    let current = state.current.meta.downgrade();
    let mut new = state.current.clone();
    let mut meta = find_with_id(current, new.meta.downgrade(), assign.meta_id).unwrap();

    let mut i = 0;

    while i < AUTOFILL_LIMIT {
        if !refine(&mut new, meta, db) {
            break;
        }

        if !state.autofill {
            break;
        }
        
        if let Some((found, found_db)) = find_autofill(new.meta.downgrade()) {
            meta = found;
            db = found_db;
        } else {
            break;
        }

        i += 1;
    }

    let prev = mem::replace(&mut state.current, new);
    state.redo.clear();
    state.undo.push(prev);

    Json(json!({}))
}

/// The leaf of `prover` whose component holds `meta`.
fn leaf(prover: &Prover, meta: &W<Meta>) -> Option<usize> {
    prover.leaves.iter().position(|f| f.borrow().component.unassigned.contains(meta))
}

/// Apply a user choice: assign `head` to `meta` in the leaf that holds it.
fn refine(prover: &mut Prover, meta: W<Meta>, head: DeBruijnIndex) -> bool {
    let Some(i) = leaf(prover, &meta) else { return false };
    let mut frame = prover.leaves[i].clone();
    frame.borrow_mut().component.next = MetaInfo::new(meta.clone());
    frame.borrow_mut().initialize(1e4, 0.0);
    let linked = meta.borrow().gamma.sub_es(head.0).linked.unwrap();
    let Some(Some(element)) = test(head, linked, meta) else { return false };
    let mut children = prover.assign(frame.clone(), element);
    prover.leaves.swap_remove(i);
    for child in children.iter_mut() {
        child.borrow_mut().compute_domain();
        prover.leaves.push(child.downgrade());
    }
    frame.borrow_mut().children = Some(children);
    prover.size += 1;
    true
}

/// Undo an assignment.
async fn undo(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    
    if let Some(prev) = state.undo.pop() {
        let new = mem::replace(&mut state.current, prev);
        state.redo.push(new);
    }
    Json(json!({}))
}

/// Redo an assignment.
async fn redo(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    
    if let Some(prev) = state.redo.pop() {
        let new = mem::replace(&mut state.current, prev);
        state.undo.push(new);
    }
    Json(json!({}))
}

/// Reset the prover to a single metavariable.
async fn reset(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    state.undo = Vec::new();
    state.redo = Vec::new();
    state.current = Prover::new(state._owned_decl.downgrade(), state.current.run.clone());
    Json(json!({}))
}

/// Attempt to complete the proof with Canonical.
async fn canonical(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let mut prover = state.current.clone();
    while !prover.leaves.is_empty() {
        if !solve(&mut prover, 0) { return Json(json!({})) }
    }
    let prev = mem::replace(&mut state.current, prover);
    state.redo.clear();
    state.undo.push(prev);
    Json(json!({}))
}

/// Attempt to complete the component of the selected metavariable with Canonical.
async fn canonical1(State(state): State<Arc<Mutex<AppState>>>, Json(solve1) : Json<Solve1>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let current = state.current.meta.downgrade();
    let mut prover = state.current.clone();
    let meta = find_with_id(current, prover.meta.downgrade(), solve1.meta_id).unwrap();
    if leaf(&prover, &meta).is_some_and(|i| solve(&mut prover, i)) {
        let prev = mem::replace(&mut state.current, prover);
        state.redo.clear();
        state.undo.push(prev);
    }
    Json(json!({}))
}

/// Run Canonical for up to one second under leaf `i` of `prover`. If it fails, `prover` is spent.
fn solve(prover: &mut Prover, i: usize) -> bool {
    let run = Run::new(None);
    prover.run = run.clone();
    thread::spawn(move || {
        thread::sleep(Duration::from_secs(1));
        run.flag.store(false, Ordering::Relaxed);
    });
    let root = prover.search_root.clone();
    let mut leaves = prover.leaves.clone();
    prover.search_root = leaves.swap_remove(i);
    let solved = prover.prove(false);
    prover.search_root = root;
    prover.leaves = leaves;
    solved
}

/// Find the selected metavariable in the corresponding position of the clone.
fn find_with_id(meta: W<Meta>, copy: W<Meta>, id: usize) -> Option<W<Meta>> {
    match &meta.borrow().assignment {
        None => {
            if (meta.borrow() as *const Meta as usize) == id {
                Some(copy)
            } else {
                None
            }
        }
        Some(assignment) => {
            for (arg, copied) in assignment.args.iter().zip(&copy.borrow().assignment.as_ref()?.args) {
                if let Some(found) = find_with_id(arg.downgrade(), copied.downgrade(), id) {
                    return Some(found);
                }
            }
            None
        }
    }
}

/// If there exists a metavariable with a single domain element, 
/// return that metavariable and the `DeBruijnIndex` of the variable.
fn find_autofill(meta: W<Meta>) -> Option<(W<Meta>, DeBruijnIndex)> {
    match &meta.borrow().assignment {
        None => {
            let domain: Vec<(DeBruijnIndex, W<Linked>)> = meta.borrow().gamma.iter()
            .filter(|(db, linked)| {
                test(db.clone(), linked.clone(), meta.clone()).is_some_and(|o| o.is_some())
            }).collect();

            if domain.len() == 1 {
                Some((meta, domain[0].0))
            } else {
                None
            }
        }
        Some(assignment) => {
            for arg in assignment.args.iter() {
                if let Some(found) = find_autofill(arg.downgrade()) {
                    return Some(found);
                }
            }
            None
        }
    }
}

/// A key-value pair, for setting options through Axum.
#[derive(Deserialize)]
struct KV {
    key: String,
    value: bool
}

/// Sets the given option flag.
async fn set(State(state): State<Arc<Mutex<AppState>>>, Json(kv) : Json<KV>) -> Json<serde_json::Value> {
    let mut state = lock(&state);

    if kv.key == "autofill" {
        state.autofill = kv.value;
    } else if kv.key == "constraints" {
        state.constraints = kv.value;
    }
    Json(json!({}))
}

