import Spanning.LevelStop

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

def cluster (t : ℕ) (v : Vertex n) :=
  group (start p t) ((start p t v).getD v)

theorem cluster_eq {t : ℕ} {v c : Vertex n} (h : start p t v = some c) :
    cluster p t v = group (start p t) c := by simp [cluster,h]

/-- A second scan of exactly the same list is used when v finalizes.
The predicate refers to the assignment before the round. -/
def witness (v c : Vertex n) :=
  let t := stop p v
  let a := start p t
  if a v = some c then none
  else (p.sample t v).find? (fun w => decide (a w = some c))

theorem witness_ok {v c w : Vertex n} (h : witness p v c = some w) :
    start p (stop p v) v ≠ some c ∧ w ∈ p.sample (stop p v) v ∧
      start p (stop p v) w = some c := by
  unfold witness at h
  dsimp only at h
  split at h
  · contradiction
  next ne =>
    have q := List.find?_some h
    exact ⟨ne,List.mem_of_find?_eq_some h,of_decide_eq_true q⟩

theorem witness_exists {v c w : Vertex n} (d : start p (stop p v) v ≠ some c)
    (s : w ∈ p.sample (stop p v) v) (e : start p (stop p v) w = some c) :
    ∃ y, witness p v c = some y := by
  unfold witness
  dsimp only
  rw [ite_eq_right d]
  cases q : (p.sample (stop p v) v).find? (fun x => decide (start p (stop p v) x = some c)) with
  | none =>
    have z := List.find?_eq_none.mp q w s
    simp [e] at z
  | some x => exact ⟨x,rfl⟩

def record (v w : Vertex n) :=
  (∃ t < p.rounds, joins p t v w) ∨ ∃ c, witness p v c = some w

instance (v w : Vertex n) : Decidable (record p v w) := by
  unfold record joins
  infer_instance

def saved := I.graph.filter fun e =>
  ∃ v w, e = key v w ∧ record p v w

theorem saved_sub : saved p ⊆ I.graph := filter_subset .. 

theorem recorded_key {v w : Vertex n} (r : record p v w) : key v w ∈ saved p := by
  have g : key v w ∈ I.graph := by
    apply (I.exactList v w).mp
    rcases r with ⟨t,_,_,_,q⟩|⟨c,h⟩
    · exact p.valid t v w (first p q).1
    · exact p.valid _ v w (witness_ok p h).2.1
  exact mem_filter.mpr ⟨g,v,w,rfl,r⟩

theorem recorded_link {v w : Vertex n} (r : record p v w) : Link (saved p) v w := by
  have h := recorded_key p r
  rcases le_total v w with le|le
  · exact .inl (by simpa [key,min_eq_left le,max_eq_right le] using h)
  · exact .inr (by simpa [key,min_eq_right le,max_eq_left le] using h)

end Spanning.Levels
