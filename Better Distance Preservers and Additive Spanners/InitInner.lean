import InitScale
namespace Better.Balls
open Finset
universe u

def Promoted (N K F b e : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W), Fintype.card W ≤ N →
    b^3*guardScale b e ≤ 64*Fintype.card W →
    ∃ (H : SimpleGraph W) (d : ℕ), Spans G H d ∧ H.edgeSet.ncard ≤ K*e*Fintype.card W ∧
      d*(b^2*e) ≤ 8*F*Fintype.card W

theorem promoted_uniform {a : ℕ} (ha : 0 < a) :
    ∃ K L : ℕ, 72 ≤ K ∧ ∀ N b e D : ℕ, 0 < b → 0 < e → 0 < D →
      (∀ d : ℕ, d^a ≤ N → d ≤ D) → Promoted.{u} N K (L*D) b e := by
  obtain ⟨C,hc,ce⟩ := ce_real.{u} (ε := 1/112) (by norm_num)
  let k := ⌈128*C⌉₊
  let K := 72+internalK a+k
  let L := 256*112+k
  refine ⟨K,L,by unfold K; omega,?_⟩
  intro N b e D hb he hd dil W inst G sz vol
  unfold guardScale at vol
  split at vol
  · rename_i hi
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
    have ceil : 128*C ≤ k := Nat.le_ceil _
    refine ⟨H,d,⟨sub,dist⟩,?_,?_⟩
    · have ck : C ≤ K := (show C ≤ k by linarith).trans
        (by exact_mod_cast (show k ≤ K by unfold K; omega))
      have t : (H.edgeSet.ncard:ℝ) ≤ (K:ℝ)*e*m := cost.trans (by
        rw [mul_right_comm (K:ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right ck (by positivity)) (min_le_left _ _)
          (by unfold l; positivity) (by positivity))
      exact_mod_cast t
    have cl : 128*C ≤ (8:ℝ)*(↑(L*D) : ℝ) := ceil.trans (by
      exact_mod_cast (show k ≤ 8*(L*D) from (show k ≤ L by unfold L; omega).trans
        ((Nat.le_mul_of_pos_right L hd).trans (Nat.le_mul_of_pos_left _ (by decide)))))
    have h := medium_real hm bp ep (by exact_mod_cast lo) (by exact_mod_cast hi)
    have t : (d:ℝ)*((b:ℝ)^2*e) ≤ 8*(↑(L*D) : ℝ)*m := by
      apply (mul_le_mul_of_nonneg_right err (by positivity : (0:ℝ) ≤ (b:ℝ)^2*e)).trans
      rw [mul_assoc C, mul_assoc C]
      apply (mul_le_mul_of_nonneg_left h hc.le).trans
      rw [← mul_assoc,mul_comm C]
      exact mul_le_mul_of_nonneg_right cl (by positivity)
    exact_mod_cast t
  · obtain ⟨H,d,span,cost,err⟩ := internal_proved ha he dil G sz
    have h := scale_error (Z := b^2*e) (by ring_nf; exact le_rfl) vol err
    have le : internalFactor D ≤ L*D := Nat.mul_le_mul_right _ (by unfold L; omega)
    exact ⟨H,d,span,cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold K; omega))),
      h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))⟩
end Better.Balls
