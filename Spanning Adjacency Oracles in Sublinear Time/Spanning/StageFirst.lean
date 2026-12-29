import Spanning.StageLaw

namespace Spanning.Stage
open Finset Scan Multi Color Shuffle
variable {n l j : ℕ} {I : Input n} {w : Vertex n → ℕ} {o : Rows n}

theorem first_cut (F : Finset ℕ) (xs : List (Vertex n))
    (hit : ∃ x ∈ xs.take l, w x ∉ F) :
    untilCenter F w (xs.take l) = untilCenter F w xs := by
  induction xs generalizing l with
  | nil => simp
  | cons x xs ih =>
    cases l with
    | zero => simp at hit
    | succ l =>
      rw [List.take_succ_cons,untilCenter,untilCenter]
      by_cases a : w x ∉ F
      · rw [ite_eq_left a,ite_eq_left a]
      · have b : ∃ y ∈ xs.take l, w y ∉ F := by
          obtain ⟨y,hy,c⟩ := hit
          rw [List.take_succ_cons,List.mem_cons] at hy
          exact ⟨y,hy.resolve_left (fun e => a (e ▸ c)),c⟩
        rw [ite_eq_right a,ite_eq_right a,ih b]

def probePrefix (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ) (v : Vertex n) :=
  if w v ∉ excluded l j then some v
  else (untilCenter (excluded l j) w (sample I v l (a v)).out).1

theorem probePrefix_eq {a : OrderTape n} (leg : a ∈ allTapes I) (lo : ¬volume I.graph ≤ n*l^2)
    (hw : w ∈ colors n l) (ok : w ∉ slow I.graph (orders I l a) l j) (v : Vertex n) :
    probePrefix I l j a w v = first I.graph (orders I l a) (excluded l j) w v := by
  have eq : orders I l a v = listing I v (a v) := by rw [orders,ite_eq_right lo]
  rw [slow,ite_eq_right lo] at ok
  rw [← probe_eq (order_low (valid_order leg l) lo),probeRows,probePrefix]
  split
  · rfl
  · rw [(sample_ok (Fintype.mem_piFinset.mp leg v) l).1,← eq]
    by_cases len : l ≤ (orders I l a v).length
    · rw [first_cut _ _ (has_center hw ok len)]
    · rw [List.take_of_length_le (le_of_not_ge len)]

noncomputable def assign (I : Input n) (l j : ℕ) (a : OrderTape n) (w : Vertex n → ℕ) :=
  if volume I.graph ≤ n*l^2 then
    Scan.install (excluded l j) w (paintAll I (excluded l j) w univ.toList).1
  else probePrefix I l j a w

theorem assign_eq {a : OrderTape n} (leg : a ∈ allTapes I) (hw : w ∈ colors n l)
    (ok : w ∉ slow I.graph (orders I l a) l j) :
    assign I l j a w = first I.graph (orders I l a) (excluded l j) w := by
  funext v
  rw [assign]
  split
  · exact assigned_at I l j w v (by assumption) (valid_order leg l)
  · exact probePrefix_eq leg (by assumption) hw ok v

end Spanning.Stage
