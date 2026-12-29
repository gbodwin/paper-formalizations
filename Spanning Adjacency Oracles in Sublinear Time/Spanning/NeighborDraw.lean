import Spanning.SinglePrefix
import Spanning.SingleLoss
import Spanning.CPUWord

namespace Spanning.Neighbor
open Random Memory Finset
variable {n j w : ℕ} {I : Input n} {v : Vertex n}

def draw (I : Input n) (v : Vertex n) (bits : Rect j w) : CPU.Task (Option (Vertex n)) :=
  let d := CPU.decode (I.degree v) bits
  ⟨d.val.bind (I.entry v),d.steps+4⟩

theorem faithful (I : Input n) (v : Vertex n) (bits : Rect j w) :
    (draw I v bits).val = (Random.choose (I.degree v) bits).bind (I.entry v) ∧
      (draw I v bits).steps ≤ 7*w+10+j*(7*w+11) := by
  obtain ⟨e,t⟩ := CPU.decode_spec (I.degree v) bits
  unfold draw
  simp only [e]
  exact ⟨trivial,by omega⟩

theorem unique {k : ℕ} {x : Rect j w} {y : Rect k w} (le : j ≤ k)
    (same : Single.agrees x y) {u : Vertex n} (h : (draw I v x).val = some u) :
    (draw I v y).val = some u := by
  rw [(faithful ..).1] at h ⊢
  cases e : Random.choose (I.degree v) x with
  | none => simp [e] at h
  | some i =>
    rw [Single.choose_keep le same e]
    rwa [e] at h

theorem empty (h : I.degree v = 0) (x : Rect j w) :
    (draw I v x).val = none := by
  rw [(faithful ..).1,h]
  cases e : Random.choose 0 x with
  | none => rfl
  | some i => exact (Nat.not_lt_zero _ (chosen_lt e)).elim

theorem neighbor_mean (I : Input n) (v : Vertex n) (g : Option (Vertex n) → ℚ) :
    mean (I.degree v) (fun i => g (I.entry v i)) =
      (∑ u ∈ (I.neighbors v).toFinset, g (some u))/((I.neighbors v).toFinset.card:ℚ) := by
  rw [mean,List.toFinset_card_of_nodup (I.unique v)]
  apply congrArg (fun z : ℚ => z / (I.degree v:ℚ))
  refine sum_bij (fun i hi => (I.neighbors v).get ⟨i,mem_range.mp hi⟩) ?_ ?_ ?_ ?_
  · exact fun i hi => List.mem_toFinset.mpr (List.get_mem ..)
  · intro i hi k hk eq
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp (I.unique v)) eq)
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hu)
    exact ⟨i.val,mem_range.mpr i.isLt,rfl⟩
  · intro i hi
    have m : i < (I.neighbors v).length := mem_range.mp hi
    simp [Input.entry,m]

end Spanning.Neighbor
