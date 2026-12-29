import Spanning.Four
import Spanning.BreadthPack

namespace Spanning.Four
open Breadth Finset

theorem forests : Forests clique [first,second] clique := by
  have a : Spans clique first := by
    apply certificate_one.mp
    apply of_cut <;> decide
  have b : Spans (clique \ first) second := by
    apply certificate_one.mp
    apply of_cut <;> decide
  have u : IsForest first := by unfold IsForest; decide
  have v : IsForest second := by unfold IsForest; decide
  have h := Forests.cons a u (Forests.cons b v (.nil _))
  simpa only [union_empty,clique] using h

def point (v w : Fin 4) := decide (v=w)

theorem minimum_size {H : Graph (Fin 4)} (h : Certificate clique H 2) :
    cycle.card ≤ H.card := by
  have low : ∀ v, min 2 (cross clique (point v)).card = 2 := by decide
  have a : ∑ _v : Fin 4, 2 ≤ ∑ v : Fin 4, (cross H (point v)).card :=
    sum_le_sum fun v _ => (low v).symm.le.trans (certificate_cut h _)
  have each : ∀ e ∈ clique, (∑ v : Fin 4, if point v e.1 ≠ point v e.2 then 1 else 0 : ℕ) = 2 :=
    by decide
  have b : ∑ v : Fin 4, (cross H (point v)).card = H.card*2 := by
    have row (v : Fin 4) : (cross H (point v)).card =
        (∑ e ∈ H, if point v e.1 ≠ point v e.2 then 1 else 0 : ℕ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      rfl
    simp only [row]
    rw [sum_comm,sum_congr rfl (fun e g => each e (h.1 g)),sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [b,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  rw [sizes.2.2.2.1]
  omega

theorem comparison :
    Simple clique ∧ Forests clique [first,second] clique ∧ Certificate clique clique 2 ∧
    Certificate clique cycle 2 ∧ (∀ H, Certificate clique H 2 → cycle.card ≤ H.card) ∧
    clique.card = 6 ∧ cycle.card = 4 := by
  exact ⟨by unfold Simple; decide,forests,repeated.certificate,cycle_cert,
    fun _ h => minimum_size h,sizes.2.2.1,sizes.2.2.2.1⟩

end Spanning.Four
