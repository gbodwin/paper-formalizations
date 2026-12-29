import PathDiscrepancy.SearchWork

namespace PathDiscrepancy.Search
variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R]
variable {a : V → V → Prop} [DecidableRel a] {w : V → V → R} {s t : V} {L : List V}

def oneWork (a : V → V → Prop) [DecidableRel a] (w : V → V → R)
    (L : List V) (s t : V) : ℕ :=
  buildWork a w L t L.length + roundWork a w t (layer a w L t L.length) s +
    cleanWork (solve a w L L.length s t)

def perPair (n : ℕ) := n*(n*quota n) + quota n + (n+1)^2

theorem one_le : oneWork a w L s t ≤ perPair L.length := by
  have len : (solve a w L L.length s t).length ≤ L.length + 1 := by
    by_cases ne : solve a w L L.length s t = []
    · simp [ne]
    exact (advance_valid w (layer_valid a w L t L.length) (s := s) ne).1
  exact Nat.add_le_add (Nat.add_le_add (build_le le_rfl) (round_le le_rfl s))
    ((clean_size _).2.trans (Nat.pow_le_pow_left len 2))

def allWork (a : V → V → Prop) [DecidableRel a] (w : V → V → R) (L : List V) :=
  (L.map fun x => (L.map fun y => oneWork a w L x y).sum).sum

theorem all_le : allWork a w L ≤ L.length * (L.length * perPair L.length) :=
  map_charge L _ _ fun _ => map_charge L _ _ fun _ => one_le

end PathDiscrepancy.Search
