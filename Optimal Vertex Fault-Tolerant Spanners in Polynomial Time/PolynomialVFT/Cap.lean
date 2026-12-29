import PolynomialVFT.Merge
import PolynomialVFT.Widths
import PolynomialVFT.Theorem52
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f k U C : ℕ}
def cap (V : Type) [Fintype V] (k : ℕ) := min k (depth V)

omit [DecidableEq V] in
theorem cap_pos (hk : 1 ≤ k) : 1 ≤ cap V k := by unfold cap depth; omega

omit [DecidableEq V] in
theorem depth_scale (hf : 1 ≤ f) :
    f^(depth V-1)*Fintype.card V^(depth V+1) ≤ (2*(f*Fintype.card V))^depth V := by
  let n := Fintype.card V
  let L := depth V
  have hn : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hm := Nat.pow_le_pow_right hf (Nat.sub_le L 1)
  rw [mul_pow,mul_pow,pow_succ n]
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul_right (n^L) hm) hn]

omit [DecidableEq V] in
theorem cap_scale (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : f ≤ Fintype.card V)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    f^(cap V k-1)*Fintype.card V^(cap V k+1) ≤ (2*U)^cap V k := by
  unfold cap
  rcases le_total k (depth V) with h | h
  · rw [min_eq_left h]
    exact hu.trans (Nat.pow_le_pow_left (by omega) _)
  · rw [min_eq_right h]
    have hh := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp ((scale hn hk).trans hu)
    exact (depth_scale hf).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)

theorem cap_result {G H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : f ≤ Fintype.card V)
    (h : Result G H w (cap V k) f C) : Result G H w k f (2*C) := by
  refine ⟨⟨h.1.1,fun F hF u v => (h.1.2 F hF u v).trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold cap; omega)) bot_le
  rcases le_total k (depth V) with ht | ht
  · rw [cap,min_eq_left ht] at h
    exact h.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by omega) _)))
  · have hh := cap_pos (V := V) hk
    rw [cap,min_eq_right ht] at h hh
    have he := units hh h (depth_scale hf)
    rw [show C*(2*(f*Fintype.card V)) = (2*C)*(f*Fintype.card V) by ring] at he
    apply le_trans (Nat.pow_le_pow_left he _)
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (scale hn hk)

omit [DecidableEq V] in
theorem cap_target (m f U k : ℕ) :
    target (Fintype.card V) m (cap V k) f (2*U) ≤
      target (Fintype.card V) m (depth V) f (2*U) := by
  unfold target cap
  gcongr
  exact min_le_right _ _

theorem randomized_uniform [NeZero f] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : 1 ≤ k) (hd : Dense G f)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      Result G (fastOutput G w (cap V k) x) w k f (2*sizeC)) ∧
    ∑ x : Batch V f (rounds V f), randomizedWork G w (cap V k) x ≤
      Fintype.card (Batch V f (rounds V f)) * (3*(16*98304*logs V*sizeC*
        target (Fintype.card V) G.edgeFinset.card (depth V) f (2*U))) := by
  have hf := NeZero.pos f
  have hc := cap_pos (V := V) hk
  constructor
  · apply le_trans _ (fast_whp G w hw hc hd.1)
    exact Nat.mul_le_mul_left _ (count_mono (fun _ hh h => hh (cap_result hk hf hd.1 h)))
  · apply le_trans (lemma45 G w hw hc hd.1 hd.2 (cap_scale hk hf hd.1 hu))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap_target _ _ _ _)))

theorem deterministic_uniform {I R : Type} [Fintype I] [Fintype R] {D B : ℕ}
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : f ≤ Fintype.card V) (h : I → V → R) (hp : package G w (cap V k) f D B h)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    let H := output G w (fast (bucketSets h) (2*cap V k-1) (10*(2+2*D)))
    Result G H w k f (2*(2*(160*D^2*(10*(2+2*D)))*20^2)) ∧
    f*work G H (cap V k) ((200*D+40)*Fintype.card I*f*Fintype.card V) (bucketSets h) ≤
      16*((200*D+40)*B)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)*
        target (Fintype.card V) G.edgeFinset.card (depth V) f (2*U) :=
  ⟨cap_result hk hf hn hp.2.1.2.2.2,(hp.2.2 _ (cap_scale hk hf hn hu)).trans
    (Nat.mul_le_mul_left _ (cap_target _ _ _ _))⟩
end PolynomialVFT
