import HandoffClock
namespace DynamicSpanners.Regroup.Link
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Task (V : Type*) := Sum (Job V) (Job V)
abbrev Server (V : Type*) := Worker V × Worker V

def imageOf (S : Finset V) (g : Stack V) := (copy S g.1,copy S g.2)
def execute (S : Finset V) (w : Server V) : Task V → Server V
  | .inl j => (perform S w.1 j,w.2)
  | .inr j => (w.1,perform S w.2 j)

def issue (S : Finset V) (g : Stack V) : Instr V → List (Task V)
  | .inl z => (jobs S g.1 z).map Sum.inl
  | .inr z => (jobs S g.2 z).map Sum.inr

theorem sync (S : Finset V) (g : Stack V) (z : Instr V) :
    (issue S g z).foldl (execute S) (imageOf S g) = imageOf S (drive g z) := by
  have aux (w v : Worker V) (js : List (Job V)) :
      (js.map Sum.inl).foldl (execute S) (w,v) = (js.foldl (perform S) w,v) ∧
      (js.map Sum.inr).foldl (execute S) (v,w) = (v,js.foldl (perform S) w) := by
    induction js generalizing w with
    | nil => exact ⟨rfl,rfl⟩
    | cons j js ih => exact ih _
  cases z with
  | inl z =>
    exact (aux _ _ _).1.trans (congrArg (fun w => (w,copy S g.2)) (coherent S g.1 z))
  | inr z =>
    exact (aux _ _ _).2.trans (congrArg (fun w => (copy S g.1,w)) (coherent S g.2 z))

variable (K d : ℕ) (E : ℕ → Edge V)
def tags (t : ℕ) := tag (wire K d E t)
def log (S : Finset V) (t : ℕ) := issue S (state K d E t) (wire K d E t)

theorem logged {K : ℕ} (hp : 0<K) (k : ℕ) (xs : List V) (t : ℕ) :
    (log K d E (sample k xs) t).length ≤ charge k K (tags K d E t) xs := by
  have z := permitted hp d E t
  unfold log tags
  cases h : wire K d E t with
  | inl p =>
    rw [h] at z
    rw [issue,List.length_map];exact charged_jobs xs k K _ p z
  | inr p =>
    rw [h] at z
    rw [issue,List.length_map];exact charged_jobs xs k K _ p z

theorem replay (S : Finset V) (t : ℕ) :
    (through (log K d E S) t).foldl (execute S) (imageOf S (view K (start V))) =
      imageOf S (state K d E t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [through,List.foldl_append,ih,log,sync]
    unfold state tape
    rw [through,List.foldl_append]; rfl

def worker (S : Finset V) (P t : ℕ) :=
  (through (serve (log K d E S) P) t).foldl (execute S) (imageOf S (view K (start V)))

def output (S : Finset V) (d : ℕ) (w : Server V) :=
  read S w.1 ∪ (read S w.2 ∪ residual d (collect w.2.state))

theorem first_ready {K : ℕ} (hp : 0<K) (x B P i : ℕ) (xs : List V)
    (fit : K*B ≤ Fintype.card V*P)
    (yes : debt (tags K d E) (draws (Fintype.card V) x d) B xs (clock i) = 0) :
    let m := history K d E i
    let S := seed x xs d
    output S d (worker K d E S P (clock i)) =
      answer (graph E i) (m.1.book K) (m.2.book K) S d := by
  intro m S
  have done := finished (tags K d E) (draws (Fintype.card V) x d) K B P xs
    (log K d E S) (clock i) (fun j _ => logged d E hp _ xs j) fit yes
  have eq : worker K d E S P (clock i) = imageOf S (view K m) := by
    rw [worker,done,replay,(boundary hp d E i).2]
  have p : m.1.graph = graph E i := (history_ok hp d E i).2
  have q : m.2.graph = residual d (m.1.book K) := (history_ok hp d E i).1.2.2
  rw [eq]
  change read S (copy S (m.1.view K)) ∪
    (read S (copy S (m.2.view K)) ∪ residual d (collect (m.2.view K))) = _
  rw [read_ok,read_ok,rem_eq,p,q]; rfl

/-- Serve, then inspect the actual first zero-debt tape. -/
def publish (x B P i : ℕ) (us : List (List V)) : Graph V :=
  let xs := (us.find? (fun ys => decide (debt (tags K d E) (draws (Fintype.card V) x d) B ys (clock i) = 0))).getD []
  let S := seed x xs d
  if debt (tags K d E) (draws (Fintype.card V) x d) B xs (clock i) = 0 ∧ xs ∈ us then
    output S d (worker K d E S P (clock i))
  else ∅

end DynamicSpanners.Regroup.Link
