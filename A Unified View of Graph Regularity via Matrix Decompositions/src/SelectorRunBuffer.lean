import SelectorRunWidth

open GraphRegularity GraphRegularity.PositiveSelector NotesBridge
namespace SelectorRun
variable {n : ℕ}
open LP

/-- Canonical row and column order for each dimension. Each small tag
list is fixed. The Fin n list and the grid are shared across all LPs. -/
def coordinates (n : ℕ) : List (Var n) :=
  let i := List.finRange n
  (([true,false] ×ˢ i).map Sum.inl) ++ ((i ×ˢ i).map Sum.inr)

def constraints (n : ℕ) : List (Row n) :=
  let i := List.finRange n
  (([true,false] ×ˢ ([true,false] ×ˢ i)).map Sum.inl) ++
  (([none,some true,some false] ×ˢ (i ×ˢ i)).map (Sum.inr ∘ Sum.inl)) ++
  (([true,false] ×ˢ [true,false]).map (Sum.inr ∘ Sum.inr))

theorem dimensions (n : ℕ) :
    (coordinates n).length = 2*n+n^2 ∧ (constraints n).length = 4*n+3*n^2+4 := by
  simp [coordinates,constraints,List.length_product]
  constructor <;> ring

theorem listed :
    (∀ v : Var n, v ∈ coordinates n) ∧ (∀ r : Row n, r ∈ constraints n) := by
  constructor
  · rintro (⟨b,i⟩|⟨i,j⟩)
    · cases b <;> simp [coordinates]
    · simp [coordinates]
  · rintro (⟨a,b,i⟩|(⟨a,i,j⟩|⟨a,b⟩))
    · cases a <;> cases b <;> simp [constraints]
    · rcases a with _|(_|_) <;> simp [constraints]
    · cases a <;> cases b <;> simp [constraints]

/-- Traversal of a dense row. Each cell is either a constant, one input
lookup, one signed indicator, or the difference of two indicators on
fixed-width tags, as in LP.coeff. The allocation includes 24 operations
per cell for indexing, comparisons, at most one subtraction, and copying. -/
def emit (f : Var n → ℚ) : List (Var n) → Run (List ℚ)
  | [] => ([],1)
  | k::ks =>
    let t := emit f ks
    (f k::t.1, t.2+24)

theorem emit_eq (f : Var n → ℚ) (ks : List (Var n)) :
    emit f ks = (ks.map f,24*ks.length+1) := by
  induction ks with
  | nil => simp [emit]
  | cons k ks ih => simp [emit,ih,Nat.mul_add]

abbrev Dense := List (List ℚ × ℚ) × List ℚ

def rows (P : Program n) (ks : List (Var n)) : List (Row n) → Run (List (List ℚ × ℚ))
  | [] => ([],1)
  | r::rs =>
    let z := emit (P.left r) ks
    let t := rows P ks rs
    ((z.1,P.right r)::t.1,z.2+t.2+16)

theorem rows_eq (P : Program n) (ks : List (Var n)) (rs : List (Row n)) :
    rows P ks rs = (rs.map (fun r => (ks.map (P.left r),P.right r)),
      rs.length*(24*ks.length+17)+1) := by
  induction rs with
  | nil => simp [rows]
  | cons r rs ih =>
    simp only [rows,emit_eq,ih,List.map_cons,List.length_cons,Prod.mk.injEq,true_and]
    ring

def encode (P : Program n) (ks : List (Var n)) (rs : List (Row n)) : Run Dense :=
  let a := rows P ks rs
  let c := emit P.goal ks
  ((a.1,c.1),a.2+c.2+4)

/-- The charge for one LP covers writing every dense entry and
24 operations per variable to copy back an optional answer. -/
theorem buffer_cost (P : Program n) :
    (encode P (coordinates n) (constraints n)).2 + 24*(coordinates n).length ≤ marshal n := by
  simp only [encode,rows_eq,emit_eq,(dimensions n).1,(dimensions n).2,marshal]
  generalize 4*n+3*n^2+4 = r
  generalize 2*n+n^2 = k
  simp only [mul_add,show r*(24*k) = 24*(r*k) by ring]
  omega

def Describes (B : Dense) (P : Program n) :=
  B.1 = (constraints n).map (fun r => ((coordinates n).map (P.left r),P.right r)) ∧
  B.2 = (coordinates n).map P.goal

theorem describes (P : Program n) :
    Describes (encode P (coordinates n) (constraints n)).1 P := by
  simp [Describes,encode,rows_eq,emit_eq]

theorem recover {P Q : Program n} {B : Dense} (h : Describes B P) (g : Describes B Q) :
    P = Q := by
  have rows' := List.map_inj_left.mp (h.1.symm.trans g.1)
  have row (r : Row n) := rows' r (listed.2 r)
  have left : P.left = Q.left := by
    funext r k
    exact List.map_inj_left.mp (Prod.mk.inj (row r)).1 k (listed.1 k)
  have right : P.right = Q.right := funext fun r => (Prod.mk.inj (row r)).2
  have goal : P.goal = Q.goal := funext fun k =>
    List.map_inj_left.mp (h.2.symm.trans g.2) k (listed.1 k)
  cases P
  cases Q
  congr

/-- Generate the canonical tags once per input dimension. -/
def tags (n : ℕ) : Run (List (Var n) × List (Row n)) :=
  let bits := [true,false]
  let u := ids n
  let i := cross u.1 bits
  let j := cross u.1 u.1
  let a := collect Sum.inl i.1
  let b := collect Sum.inr j.1
  let c := cat b.1 a.1
  let p := cross i.1 bits
  let q := cross j.1 [none,some true,some false]
  let r := cross bits bits
  let x := collect Sum.inl p.1
  let y := collect (Sum.inr ∘ Sum.inl) q.1
  let z := collect (Sum.inr ∘ Sum.inr) r.1
  let v := cat y.1 x.1
  let w := cat z.1 v.1
  ((c.1,w.1),u.2+i.2+j.2+a.2+b.2+c.2+p.2+q.2+r.2+x.2+y.2+z.2+v.2+w.2+24)

theorem tags_eq (n : ℕ) :
    (tags n).1 = (coordinates n,constraints n) := by
  simp only [tags,coordinates,constraints,ids_eq,cross_eq,collect_eq,cat_eq]

theorem tags_work (n : ℕ) :
    (tags n).2 ≤ 500*(n+1)^2 := by
  simp only [tags,ids_eq,cross_eq,collect_eq,cat_eq,List.length_product,
    List.length_map,List.length_append,List.length_finRange,List.length_cons,List.length_nil]
  ring_nf
  omega

/-- The external optimizer accepts rational arrays with canonical implicit
indices. Its reply is indexed by the original variables. -/
abbrev DenseOptimizer (n : ℕ) := Dense → Option (Var n → ℚ)

def asLP (L : DenseOptimizer n) : Optimizer n :=
  fun P => L (encode P (coordinates n) (constraints n)).1

def buffered (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) : Answer n :=
  let t := tags n
  let opt : Optimizer n := fun P => L (encode P t.1.1 t.1.2).1
  let a := run (adapter opt) A d
  ⟨a.masks,a.work+t.2+5,a.queries⟩

def bufferedCost (n w : ℕ) := budget n w + 500*(n+1)^2+5

theorem buffered_ok (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) :
    let ans := buffered L A d
    ans.masks = select (adapter (asLP L)) A d ∧
    ans.work ≤ bufferedCost n (W d) ∧ ans.queries = (W d)^2*n^2 := by
  obtain ⟨e,c,q⟩ := run_ok (adapter (asLP L)) A d
  unfold buffered
  dsimp only
  rw [tags_eq]
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add c (tags_work n)) _,q⟩

variable {b s : ℕ}

/-- Positive-cost endpoint with the actual finite list program, dense LP
handoff, and a common bound on rational operands for score and LP data.
No bound on the optimizer's own internal runtime is assumed here. -/
theorem exact_costed {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
    (hn : ∀ p, 0 ≤ A p) (hw : 0 < W d) (ha : Input A b)
    (hl : Exact (asLP L)) (hs : OutputBound (asLP L) (b+2*W d+1) s) :
    let ans := buffered L A d
    let u := width n b s (W d)
    ans.masks = select (adapter (asLP L)) A d ∧
    ans.work ≤ bufferedCost n (W d) ∧ ans.queries = (W d)^2*n^2 ∧
    (∀ g ∈ requests d, BranchData A d (asLP L) g u) ∧ (∀ C, ScoreData A d C u) ∧
    ∃ D, ans.masks = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| := by
  obtain ⟨e,c,q⟩ := buffered_ok L A d
  obtain ⟨a,z,_⟩ := width_ok ha hs
  exact ⟨e,c,q,a,z,e.symm ▸ absolute hn (solves hl A d) hw⟩

theorem zero_buffered (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ)
    (hw : W d = 0) :
    let ans := buffered L A d
    ans.masks = none ∧ ans.queries = 0 ∧ ans.work ≤ bufferedCost n 0 ∧
      ∀ S, volN d S = 0 := by
  obtain ⟨e,c,q⟩ := buffered_ok L A d
  obtain ⟨z,h⟩ := zero_total (adapter (asLP L)) A d hw
  rw [hw] at c q
  exact ⟨e.trans z,by simpa using q,c,h⟩

end SelectorRun
