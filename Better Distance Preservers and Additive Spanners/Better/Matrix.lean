import Better.Delete
namespace Better.Matrix
open Delete

abbrev Arc (n : ℕ) := Fin n × Fin n
variable {n : ℕ} {A : Edges (Fin n)} {M : Array Bool}

def und (e : Arc n) : Sym2 (Fin n) := s(e.1,e.2)
def index (x y : Fin n) := n*x.val + y.val

theorem bound (x y : Fin n) : index x y < n^2 := by
  unfold index
  exact (Nat.add_lt_add_left y.isLt _).trans_le (by
    rw [← Nat.mul_succ,sq]
    exact Nat.mul_le_mul_left _ x.isLt)

theorem same {x y u v : Fin n} : index x y = index u v ↔ x = u ∧ y = v := by
  constructor
  · intro eq
    have a := congrArg (fun i => i/n) eq
    have b := congrArg (fun i => i%n) eq
    have h : 0 < n := x.pos
    simp only [index,Nat.mul_add_div h,Nat.div_eq_of_lt y.isLt,Nat.div_eq_of_lt v.isLt,
      Nat.add_zero] at a
    simp only [index,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt,Nat.mod_eq_of_lt v.isLt] at b
    exact ⟨Fin.ext a,Fin.ext b⟩
  rintro ⟨rfl,rfl⟩
  rfl

def read (M : Array Bool) (x y : Fin n) : Bool := M.getD (index x y) false

/-- A simple graph has a zero diagonal. Even a diagonal input writes twice. -/
def patch (M : Array Bool) (e : Arc n) (on : Bool) :=
  let bit := on && decide (e.1 ≠ e.2)
  (M.setIfInBounds (index e.1 e.2) bit).setIfInBounds (index e.2 e.1) bit

structure Models (M : Array Bool) (A : Edges (Fin n)) : Prop where
  size : M.size = n^2
  lookup : ∀ x y, read M x y = true ↔ (graph A).Adj x y

theorem Models.in_bounds (h : Models M A) (x y : Fin n) : index x y < M.size :=
  h.size.symm ▸ bound x y

theorem changed (h : M.size = n^2) (e : Arc n) (on : Bool) (x y : Fin n) :
    read (patch M e on) x y =
      if s(x,y) = und e then on && decide (x ≠ y) else read M x y := by
  rcases e with ⟨u,v⟩
  simp only [read,patch,und,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds,h,bound,ite_true,same,Sym2.eq_iff]
  split_ifs <;> simp_all <;> grind

theorem put (h : Models M A) (e : Arc n) :
    Models (patch M e true) (insert (und e) A) := by
  refine ⟨by simp [patch,h.size],?_⟩
  intro x y
  rw [changed h.size]
  change _ ↔ x ≠ y ∧ s(x,y) ∈ insert (und e) A
  rw [Finset.mem_insert]
  split
  · simp_all
  · rw [h.lookup]
    simp_all [graph]

theorem dropEdge (h : Models M A) (e : Arc n) :
    Models (patch M e false) (A.erase (und e)) := by
  refine ⟨by simp [patch,h.size],?_⟩
  intro x y
  rw [changed h.size]
  change _ ↔ x ≠ y ∧ s(x,y) ∈ A.erase (und e)
  rw [Finset.mem_erase]
  split
  · simp_all
  · rw [h.lookup]
    simp_all [graph]

theorem erase_semantics (h : Models M A) (e : Arc n) (x y : Fin n) :
    read (patch M e false) x y = true ↔ ((graph A).deleteEdges {und e}).Adj x y := by
  rw [(dropEdge h e).lookup,SimpleGraph.deleteEdges_adj]
  simp only [graph,Finset.mem_erase,Set.mem_singleton_iff]
  tauto

def load (es : List (Arc n)) : Array Bool :=
  es.foldl (fun D e => patch D e true) (Array.replicate (n^2) false)

theorem load_models (es : List (Arc n)) : Models (load es) (es.map und).toFinset := by
  induction es using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [load],?_⟩
    intro x y
    simp [load,read,Array.getD_eq_getD_getElem?,bound,graph]
  | append_singleton es e ih =>
    simpa [load,List.foldl_append,Finset.union_comm] using put ih e

end Better.Matrix
