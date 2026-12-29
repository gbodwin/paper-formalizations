import HandoffIndex
namespace DynamicSpanners.Regroup.Link
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Buckets indexed by ordered center pair. -/
abbrev Table (V : Type*) := Edge V → Graph V
def index (S : Finset V) (g : Scene V) : Table V :=
  fun p => g.graph.filter fun e => p ∈ keys S g e

def setArc (S : Finset V) (g : Scene V) (t : Table V) (e : Edge V) : Table V :=
  fun p => if p ∈ keys S g e then insert e (t p) else (t p).erase e

def refreshBoth (S : Finset V) (g : Scene V) (t : Table V) (e : Edge V) :=
  setArc S g (setArc S g t e) e.swap

theorem set_mem (S : Finset V) (g : Scene V) (t : Table V) (e a p : Edge V) :
    a ∈ setArc S g t e p ↔ if a=e then p ∈ keys S g a else a ∈ t p := by
  by_cases h : a=e
  · subst a;unfold setArc;split <;> simp_all
  · unfold setArc;split <;> simp [h]

theorem many (S : Finset V) (g : Scene V) (t : Table V) (es : List (Edge V)) (a p : Edge V) :
    a ∈ es.foldl (refreshBoth S g) t p ↔
    if a ∈ es ∨ a.swap ∈ es then p ∈ keys S g a else a ∈ t p := by
  induction es generalizing t with
  | nil => simp
  | cons e es ih =>
    have q : a = e.swap ↔ a.swap = e := by
      constructor
      · intro h;rw [h,Prod.swap_swap]
      · intro h;rw [←h,Prod.swap_swap]
    rw [List.foldl_cons,ih]
    simp only [refreshBoth,set_mem,List.mem_cons]
    split_ifs <;> grind

structure Worker (V : Type*) where
  state : Scene V
  table : Table V

inductive Job (V : Type*)
  | beginOp (z : Op V)
  | visit (e : Edge V)

def copy (S : Finset V) (g : Scene V) : Worker V := ⟨g,index S g⟩

def perform (S : Finset V) (w : Worker V) : Job V → Worker V
  | .beginOp z =>
    let g := act w.state z
    ⟨g,refreshBoth S g w.table z.tag⟩
  | .visit e => ⟨w.state,refreshBoth S w.state w.table e⟩

def jobs (S : Finset V) (g : Scene V) (z : Op V) :=
  Job.beginOp z :: (scan S g z).map Job.visit

theorem visits (S : Finset V) (g : Scene V) (t : Table V) (es : List (Edge V)) :
    (es.map Job.visit).foldl (perform S) ⟨g,t⟩ = ⟨g,es.foldl (refreshBoth S g) t⟩ := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih => exact ih _

theorem coherent (S : Finset V) (g : Scene V) (z : Op V) :
    (jobs S g z).foldl (perform S) (copy S g) = copy S (act g z) := by
  unfold jobs copy
  rw [List.foldl_cons,perform,visits]
  congr 1
  funext p
  ext a
  have eq := many S (act g z) (index S g) (z.tag :: scan S g z) a p
  rw [List.foldl_cons] at eq
  rw [eq]
  have trim (t : Scene V) : a ∈ index S t p ↔ p ∈ keys S t a := by
    rw [index,mem_filter]
    by_cases h : a ∈ t.graph <;> simp [keys,h]
  rw [trim (act g z)]
  split
  · rfl
  next n =>
    rw [trim]
    exact (congrArg (fun X => p ∈ X) (stable_key S g z a (not_or.mp n).1 (not_or.mp n).2)).to_iff

omit [Fintype V] in
theorem charged_jobs (xs : List V) (k K : ℕ) (g : Scene V) (z : Op V) (h : legal K g z) :
    (jobs (sample k xs) g z).length ≤ charge k K z.tag xs := by
  cases z with
  | arc | idle => simp [jobs,scan,charge]
  | cell u p =>
    obtain ⟨j,x⟩ := p
    have cap : (insert x (g.cells u j)).card ≤ K := by
      by_cases m : x ∈ g.cells u j
      · rw [insert_eq_of_mem m];exact h.1
      · simpa [run,flip,m] using h.2
    by_cases m : x ∈ sample k xs
    · have a : marked k (u,x) xs := .inr m
      simp [jobs,scan,m,charge,Op.tag,a]; omega
    · simp [jobs,scan,m,charge]

def read (S : Finset V) (w : Worker V) :=
  spokes S (collect w.state) ∪ (S ×ˢ S).biUnion fun p => pick (w.table p)

theorem read_ok (S : Finset V) (s : Bank V) (K : ℕ) :
    read S (copy S (s.view K)) = emit s.graph (s.book K) S := by
  have eq : index S (s.view K) = bucket s.graph (s.book K) S := by
    funext p
    ext a
    rw [← keys_mem,index,mem_filter]
    by_cases h : a ∈ s.graph <;> simp [keys,Bank.view,h]
  have p : spokes S (collect (s.view K)) = spokes S (s.book K) :=
    bank_union s K (fun r => addr r.1 (lamp S r.2)) (by simp [lamp,first,addr])
  simp [read,copy,p,eq,emit]
end DynamicSpanners.Regroup.Link
