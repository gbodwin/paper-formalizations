import OnlineReachabilityPreservers.ReturnPacking
import OnlineReachabilityPreservers.ReturnClean

/-! Give each vertex unit weight. A vertex in the chosen union receives
another T−1 units, enough to cover any terminal with a landing there. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
variable {n p h T M W F R : ℕ} {rows : Fin p → List (Fin n)}

def price (X : Finset (Fin n)) (T : ℕ) (x : Fin n) : ℕ :=
  1 + if x ∈ X then T-1 else 0

theorem enough (X A : Finset (Fin n))
    (ok : T ≤ A.card ∨ (A ∩ X).Nonempty) : T ≤ ∑ x ∈ A, price X T x := by
  rcases ok with big|⟨x,both⟩
  · apply big.trans
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum (s := A) (f := fun _ => 1) (g := price X T) fun x _ => Nat.le_add_right ..)
  apply le_trans _ (single_le_sum (f := price X T) (fun _ _ => Nat.zero_le _) (mem_inter.mp both).1)
  simp only [price,ite_eq_left (mem_inter.mp both).2]
  omega

theorem total_price (X : Finset (Fin n)) (T : ℕ) :
    (∑ x, price X T x) = n + X.card*(T-1) := by
  simp only [price,sum_add_distrib,← sum_filter]
  rw [show univ.filter (fun x => x ∈ X) = X by ext; simp]
  simp

theorem Affordable.mono {B C : ℕ} (a : Affordable n p M h W F T)
    (bw : B ≤ W) (cf : C ≤ F) : Affordable n p M h B C T :=
  le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.mul_le_mul_right _ bw)
    (Nat.mul_le_mul_right _ cf))) a

def NoPacking (rows : Fin p → List (Fin n)) (h T R : ℕ) : Prop :=
  ∀ B, Packing rows h T B → B.card ≤ R

def Test (n p M h T R : ℕ) : Prop :=
  Affordable n p M h (n + R*(T-1)^2) (R*(2*(h+1))*T) T

theorem certificate (ss : ∀ i, (rows i).Nodup) (small : NoPacking rows h T R)
    (test : Test n p M h T R) :
    ∃ E w fee, Covers rows h E w fee T ∧
      Affordable n p M h (∑ x, w x) ((∑ t, fee t) + E.card * T) T := by
  obtain ⟨B,valid,E,X,bE,bX,good⟩ := packing_cover ss h T
  have bound := small B valid
  refine ⟨E,price X T,fun _ => 0,?_,?_⟩
  · intro kept sub avoid t on
    exact (enough _ _ (good kept sub avoid t on)).trans (Nat.le_add_right ..)
  apply Affordable.mono test
  · rw [total_price,sq,← mul_assoc R]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bX.trans (Nat.mul_le_mul_right _ bound))) _
  simp only [sum_const_zero,zero_add]
  exact Nat.mul_le_mul_right _ (bE.trans (Nat.mul_le_mul_right _ bound))

end OnlineReachabilityPreservers.Detour.Interior
