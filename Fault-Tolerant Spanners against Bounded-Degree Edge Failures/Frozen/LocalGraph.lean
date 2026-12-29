prelude
import Exponential
namespace LocalGraph
open JointCover Coins Sample Rounding Grid Balls
variable {n k b d : Nat}
abbrev V (n : Nat) := Fin n
abbrev E (n : Nat) := V n × V n
abbrev State (n : Nat) := E n → Bool

def vs (n : Nat) := List.finRange n
def allPairs (n : Nat) := (vs n).flatMap fun x => (vs n).map (Prod.mk x)
def key (x y : V n) : E n := if x.val ≤ y.val then (x,y) else (y,x)
def graph (f : State n) := (allPairs n).filter fun e => decide (e.1.val < e.2.val) && f e
def samples (n b : Nat) := space b (allPairs n)
def row (x : V n) := (vs n).erase x
def rest (x y : V n) := (row x).erase y
def unit (x : V n) (z : V n) (f : State n) := f (key x z)
def adj (f : State n) (x : V n) := (row x).filter fun z => unit x z f
def common (f : State n) (x y : V n) :=
  (rest x y).filter fun z => unit x z f && unit y z f

@[simp] theorem mem (x : V n) : x ∈ vs n := by simp [vs]
theorem nd (n : Nat) : (vs n).Nodup := distinct_indices _
@[simp] theorem size (n : Nat) : (vs n).length = n := by simp [vs]
@[simp] theorem pair (e : E n) : e ∈ allPairs n := by cases e; simp [allPairs]
theorem inventory (n : Nat) : (allPairs n).length = n*n := by
  rw [allPairs,List.length_flatMap]
  simpa [mass] using mconst (vs n) n
theorem simple (f : State n) : (graph f).Nodup := by
  apply List.filter_sublist.nodup
  refine uniqJoin (nd _) Prod.fst (fun x => uniqMap (nd _) ?_) ?_
  · exact fun _ _ h => (Prod.mk.inj h).2
  · intro x a h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
theorem row_nd (x : V n) : (row x).Nodup := (nd _).erase _
theorem rest_nd (x y : V n) : (rest x y).Nodup := (row_nd _).erase _
theorem row_len (x : V n) : (row x).length = n-1 := by
  rw [row,List.length_erase_of_mem (mem _),size]
@[simp] theorem row_mem (x z : V n) : z ∈ row x ↔ z ≠ x := by
  by_cases h : z = x
  · subst z
    simp [row,(nd n).not_mem_erase]
  · rw [row,List.mem_erase_of_ne h]; simp [h]
@[simp] theorem rest_mem (x y z : V n) : z ∈ rest x y ↔ z ≠ x ∧ z ≠ y := by
  by_cases h : z = y
  · subst z; simp [rest,(row_nd x).not_mem_erase]
  · rw [rest,List.mem_erase_of_ne h,row_mem]; simp [h]

theorem orient (x y : V n) : key x y = (x,y) ∨ key x y = (y,x) := by
  unfold key; split <;> simp
theorem sides {x y a c : V n} (h : key x y = key a c) :
    (x = a ∧ y = c) ∨ (x = c ∧ y = a) := by
  unfold key at h
  split at h <;> split at h <;> simp at h <;> first | exact .inl h | exact .inr h | exact .inl h.symm | exact .inr h.symm
theorem inject {x y z : V n} (hne : z ≠ y) : key x z ≠ key x y := by
  intro h; rcases sides h with hh|hh
  · exact hne hh.2
  · exact hne (hh.2.trans hh.1)
theorem commute (x y : V n) : key x y = key y x := by
  by_cases h : x = y
  · rw [h]
  have ne : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold key; split <;> split <;> first | rfl | omega

@[simp] theorem neighbors (f : State n) (x z : V n) :
    z ∈ adj f x ↔ z ≠ x ∧ f (key x z) = true := by simp [adj,unit]
theorem sym {f : State n} {x z : V n} (h : z ∈ adj f x) : x ∈ adj f z := by
  rw [neighbors,commute]
  exact ⟨Ne.symm ((neighbors _ _ _).mp h).1,((neighbors _ _ _).mp h).2⟩
theorem exists_edge {f : State n} {x z : V n} (h : z ∈ adj f x) :
    key x z ∈ graph f := by
  obtain ⟨hn,he⟩ := (neighbors _ _ _).mp h
  have ne : z.val ≠ x.val := fun e => hn (Fin.ext e)
  have hl : (key x z).1.val < (key x z).2.val := by unfold key; split <;> simp <;> omega
  simp [graph,he,hl]
theorem shared (f : State n) (x y z : V n) :
    z ∈ common f x y ↔ z ∈ adj f x ∧ z ∈ adj f y := by
  simp [common,unit,and_assoc,and_left_comm]
end LocalGraph
