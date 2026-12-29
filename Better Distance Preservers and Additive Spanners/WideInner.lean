import WideExponents
namespace Better.Balls
universe u

def AtVolume (N K F Q e b Z : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (G : SimpleGraph W), Fintype.card W ≤ N →
    b^3*Q ≤ 64*Fintype.card W →
    ∃ (H : SimpleGraph W) (d : ℕ), Spans G H d ∧ H.edgeSet.ncard ≤ K*e*Fintype.card W ∧
      d*Z ≤ 8*F*Fintype.card W

theorem wide_inner {a : ℕ} (ha : 0 < a) :
    ∃ K L : ℕ, 72 ≤ K ∧ ∀ N b e q D : ℕ, 0 < b → 0 < e → 0 < q → 0 < D →
      (∀ d : ℕ, d^a ≤ N → d ≤ D) → q^3 ≤ e^2 → e^2 ≤ 8*q^3 →
      b ≤ e^2 → e ≤ b^2 → AtVolume.{u} N K (L*D) (b*q) e b (wideScale a b e q) := by
  obtain ⟨C,hc,sp⟩ := mixed_real.{u} (ε := 1/(a:ℝ)) (by positivity)
  let k := ⌈512*C⌉₊
  let K := 72+k
  let L := k*(4*2^a)
  refine ⟨K,L,by unfold K; omega,?_⟩
  intro N b e q D hb he hq hd dil width lower mid hi W inst G size vol
  let m := Fintype.card W
  have lo := wide_volume lower vol
  have hm : 1 ≤ (m:ℝ) := by
    have hn : 1 ≤ Fintype.card W := by
      by_contra! bad
      have hp : 0 < b^12*e^2 := by positivity
      rw [show Fintype.card W = 0 by omega] at lo
      simp at lo
      omega
    exact_mod_cast hn
  have ep : 1 ≤ (e:ℝ) := by exact_mod_cast (show 1 ≤ e from he)
  have bp : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  let l := min (e:ℝ) ((m:ℝ)^(1/3:ℝ))
  obtain ⟨H,d,sub,dist,cost,err⟩ := sp G l
    (le_min ep (Real.one_le_rpow hm (by norm_num))) (min_le_right _ _)
  have ceil : 512*C ≤ k := Nat.le_ceil _
  refine ⟨H,d,⟨sub,dist⟩,?_,?_⟩
  · have ck : C ≤ K := (show C ≤ k by linarith).trans
      (by exact_mod_cast (show k ≤ K by unfold K; omega))
    have t : (H.edgeSet.ncard:ℝ) ≤ (K:ℝ)*e*m := cost.trans (by
      rw [mul_right_comm (K:ℝ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ck (by positivity)) (min_le_left _ _)
        (by unfold l; positivity) (by positivity))
    exact_mod_cast t
  have h := middle_terms hm bp ep (q := q) (by exact_mod_cast hq)
    (by exact_mod_cast lo) (by exact_mod_cast width) (by exact_mod_cast mid) (by exact_mod_cast hi)
  have t : (d:ℝ)*((b:ℝ)^2*e*q) ≤ (k:ℝ)*D*m := by
    apply (mul_le_mul_of_nonneg_right err
      (by positivity : (0:ℝ) ≤ (b:ℝ)^2*e*q)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*(m:ℝ)^(1/(a:ℝ)))).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (local_slack ha hd size dil) hc.le) (by positivity : (0:ℝ) ≤ 256*m)).trans
    rw [show C*(2*(D:ℝ))*(256*m) = 512*C*D*m by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ceil (by positivity)) (by positivity)
  have raw : d*(b^2*e*q) ≤ k*D*m := by exact_mod_cast t
  calc
    _ = (4*2^a)*(d*(b^2*e*q)) := by unfold wideScale; ring
    _ ≤ (4*2^a)*(k*D*m) := Nat.mul_le_mul_left _ raw
    _ = L*D*m := by unfold L; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
end Better.Balls
