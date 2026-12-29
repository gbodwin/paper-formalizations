import Spanning.Prereq
import Spanning.PaintCost

namespace Spanning.Prepare
open Color Finset Regular Scan Shuffle
variable {n D C r : ℕ} {I : Input n} {c : Vertex n → Vertex n} {es : List (Edge n)}
  {m : Mode} {d : Tables n}

theorem decoded (h : Represents d c (build I.graph m c es)) :
    Decodes m I (some d) (response I.graph m c es) := by
  apply of_ordinary _ _ _ _ h.ready
  intro u v
  change (I.adj u v && (check m d u v).val) = true ↔ _
  rw [h.same_query]
  simp only [Bool.and_eq_true,Input.adj,decide_eq_true_eq,response,Finset.mem_filter]
  cases m <;> simp [check,Memory.CPU.seq_val,key,Memory.CPU.load,
    Regular.left,Regular.combine,(test_key ..).1,PairSet.member,Regular.absent,Mode.key,and_assoc]

def reject (n D C : ℕ) := range (D-100*C*Nat.clog 2 n)

noncomputable def paintedRows (I : Input n) (D C : ℕ) (w : Vertex n → ℕ) :=
  paintAll I (reject n D C) w univ.toList

noncomputable def labels (I : Input n) (D C : ℕ) (w : Vertex n → ℕ) :=
  fun v => (install (reject n D C) w (paintedRows I D C w).1 v).getD v

theorem labels_eq (I : Input n) (D C : ℕ) (w : Vertex n → ℕ) :
    labels I D C w = centers I.graph D C w := by
  funext v
  simp only [labels,centers,paintedRows,reject,install,painted,label,assign]

theorem painting {w : Vertex n → ℕ} (hc : w ∈ words (Vertex n) (range D))
    (ok : w ∉ badCenters I.graph D C) (hn : 1 < n) (scale : D ≤ C*n)
    (upper : ∀ v, deg I.graph v ≤ C*D) :
    (paintedRows I D C w).2 ≤ 426*n*C^2*Nat.clog 2 n := by
  have a := center_supply hc ok
  simp only [Fintype.card_fin] at a
  have b := small_centers scale (Nat.clog_pos (by decide) hn) a.2
  rw [paintedRows,paint_price _ _ _ _ (nodup_toList _),toList_toFinset,← sum_filter]
  calc
    _ ≤ ∑ _ ∈ chosen (reject n D C) w, C*D := sum_le_sum fun v _ => upper v
    _ = (chosen (reject n D C) w).card*D*C := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring
    _ ≤ 426*n*C*Nat.clog 2 n*C := Nat.mul_le_mul_right _ b
    _ = _ := by ring

end Spanning.Prepare
