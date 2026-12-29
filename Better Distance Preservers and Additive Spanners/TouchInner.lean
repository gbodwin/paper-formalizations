import TouchScale
namespace Better.Balls
open Finset
universe u

def PromotedAt (N K F b e Z : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W), Fintype.card W ≤ N →
    b^3*guardScale b e ≤ 64*Fintype.card W →
    ∃ (H : SimpleGraph W) (d : ℕ), Spans G H d ∧ H.edgeSet.ncard ≤ K*e*Fintype.card W ∧
      d*Z ≤ 8*F*Fintype.card W

theorem strong_inner (a : ℕ) :
    ∃ K L : ℕ, 72 ≤ K ∧ ∀ N b e D : ℕ, 0 < b → 0 < e → 0 < D →
      e^2 ≤ b → PromotedAt.{u} N K (L*D) b e (contactScale a b e) := by
  obtain ⟨C,hc,ce⟩ := ce_real.{u} (ε := 1/512) (by norm_num)
  let k := ⌈128^2*C⌉₊
  let K := 72+k
  let L := k*(2*2^a)
  refine ⟨K,L,by unfold K; omega,?_⟩
  intro N b e D hb he hd hi W inst G _ vol
  have low : e ≤ b^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) e).trans
    (hi.trans (Nat.le_self_pow (by decide) _))
  unfold guardScale at vol
  rw [ite_eq_left low] at vol
  let m := Fintype.card W
  have lo := volume_root he vol
  have hp : 0 < b^8*e := by positivity
  have hm : 1 ≤ (m:ℝ) := by
    have hn : 1 ≤ Fintype.card W := by
      by_contra! bad
      rw [show Fintype.card W = 0 by omega] at lo
      simp at lo
      omega
    exact_mod_cast hn
  have ep : 1 ≤ (e:ℝ) := by exact_mod_cast (show 1 ≤ e from he)
  have bp : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  let l := min (e:ℝ) ((m:ℝ)^(1/3:ℝ))
  obtain ⟨H,d,sub,dist,cost,err⟩ := ce G l
    (le_min ep (Real.one_le_rpow hm (by norm_num))) (min_le_right _ _)
  have ceil : 128^2*C ≤ k := Nat.le_ceil _
  refine ⟨H,d,⟨sub,dist⟩,?_,?_⟩
  · have ck : C ≤ K := (show C ≤ k by linarith).trans
      (by exact_mod_cast (show k ≤ K by unfold K; omega))
    have t : (H.edgeSet.ncard:ℝ) ≤ (K:ℝ)*e*m := cost.trans (by
      rw [mul_right_comm (K:ℝ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ck (by positivity)) (min_le_left _ _)
        (by unfold l; positivity) (by positivity))
    exact_mod_cast t
  have h := tight_real hm bp ep (w := liftWidth e)
    (by exact_mod_cast (show 0 < liftWidth e by unfold liftWidth; omega))
    (by exact_mod_cast lo) (by exact_mod_cast hi) (by exact_mod_cast (lift_limits he).2)
  have t : (d:ℝ)*((b:ℝ)^2*e*liftWidth e) ≤ (k:ℝ)*m := by
    apply (mul_le_mul_of_nonneg_right err (by positivity :
      (0:ℝ) ≤ (b:ℝ)^2*e*liftWidth e)).trans
    rw [mul_assoc C, mul_assoc C]
    apply (mul_le_mul_of_nonneg_left h hc.le).trans
    rw [← mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_right ceil (by positivity)
  have raw : d*(b^2*e*liftWidth e) ≤ k*m := by exact_mod_cast t
  calc
    _ = (2*2^a)*(d*(b^2*e*liftWidth e)) := by unfold contactScale; ring
    _ ≤ (2*2^a)*(k*m) := Nat.mul_le_mul_left _ raw
    _ = L*m := by unfold L; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right L hd).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
end Better.Balls
