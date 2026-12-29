import RuleRegret
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open Algorithmic Learn Algorithmic.Quad
variable {V : Type} [Fintype V] (rule : Rule V)
open Appendix
variable [Nonempty V] {Q : Mat V → Cut V} {κ : ℕ} {A : Mat V} {τ B : ℝ} {d : V → ℝ} {s : ℕ}
theorem certificate_bound {M : Mat V} (vec : VectorEstimate M)
    {Q : Mat V → Cut V} {κ : ℕ} (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (hp : 0 < |rect M (Q M)|) {G : ℝ} (hg : ∀ C, |rect M C| ≤ G)
    (C : Cut V) {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    let w := certificate rule Q κ M
    2*a*b*|rect M C| ≤ (H κ:ℝ)*G*(a^2*vol w C.1 + b^2*vol w C.2) := by
  let w := certificate rule Q κ M
  have side (x : ℝ) (hx : x^2 = a^2) : 2*x*b*rect M C ≤
      (H κ:ℝ)*G*(a^2*vol w C.1 + b^2*vol w C.2) := by
    have hh := selected rule vec hk hq hp (indicator C x b)
    have v : 0 ≤ ∑ i, w i * Quad.sq (indicator C x b) i :=
      sum_nonneg fun i _ => mul_nonneg ((choose_prob rule M _ _).1 i) (by unfold Quad.sq; positivity)
    have g := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hg (Q M)) (by positivity : (0:ℝ) ≤ 8*κ+1)) v
    rw [cross_indicator,sq_indicator,hx] at hh
    rw [sq_indicator,hx] at g
    unfold H
    push_cast
    linarith only [hh,g]
  rcases le_total 0 (rect M C) with h|h
  · rw [abs_of_nonneg h]; exact side a rfl
  · rw [abs_of_nonpos h]
    linarith only [side (-a) (by ring)]
theorem heavy {M : Mat V} (vec : VectorEstimate M)
    {Q : Mat V → Cut V} {κ : ℕ} (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (pos : 0 < total M) (S : V → Bool)
    (apart_bound : ∀ C, apart S C → 2*|rect M C| ≤ total M) :
    4 ≤ (L κ:ℝ) * vol (certificate rule Q κ M) S := by
  let w := certificate rule Q κ M
  have hw : Prob w := choose_prob rule M _ _
  obtain ⟨C,_,hg⟩ := exists_max_image univ (fun C => |rect M C|) univ_nonempty
  let G := |rect M C|
  have g (D : Cut V) : |rect M D| ≤ G := hg D (mem_univ D)
  have wt : rect M (whole V) = total M := by simp [whole,rect,inside,total]
  have tg : total M ≤ G := by simpa [wt,abs_of_pos pos] using g (whole V)
  have gp := pos.trans_le tg
  have pp : 0 < |rect M (Q M)| :=
    pos_of_mul_pos_right (gp.trans_le (hq M C)) (Nat.cast_nonneg _)
  let h : ℝ := H κ
  have hp : 0 < h := by unfold h H; positivity
  by_contra! small
  have lo : (4*h)^2 * vol w S < 1 := by
    unfold L at small
    push_cast at small
    unfold h H
    unfold H at small
    push_cast at small ⊢
    linarith only [small]
  obtain ⟨X,Y,Z,sx,sy,sz,eq⟩ := pieces M C S
  have ltX : 4*|rect M X| < G := by
    have cert := certificate_bound rule vec hk hq pp g X (show 0 ≤ 4*h by positivity) zero_le_one
    have m := (mul_le_mul_of_nonneg_left (vol_mono hw sx) (sq_nonneg (4*h))).trans_lt lo
    have n := vol_one hw X.2
    have a : (4*h)^2 * vol w X.1 + 1^2 * vol w X.2 < 2 := by linarith
    have b := mul_lt_mul_of_pos_left a (mul_pos hp gp)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [cert,b]
  have ltY : 4*|rect M Y| < G := by
    have cert := certificate_bound rule vec hk hq pp g Y zero_le_one (show 0 ≤ 4*h by positivity)
    have m := (mul_le_mul_of_nonneg_left (vol_mono hw sy) (sq_nonneg (4*h))).trans_lt lo
    have n := vol_one hw Y.1
    have a : 1^2 * vol w Y.1 + (4*h)^2 * vol w Y.2 < 2 := by linarith
    have b := mul_lt_mul_of_pos_left a (mul_pos hp gp)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [cert,b]
  have abc : G ≤ |rect M X| + |rect M Y| + |rect M Z| := by
    unfold G
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith only [abc,ltX,ltY,apart_bound Z sz,tg]
theorem short_list (vec : ∀ M : Mat V, VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ) (ht : 0 < τ)
    (hs : 0 < s) (h : Pseudo A d s B) (hb : B ≤ Real.sqrt s * τ / 2) :
    (decompose rule Q κ A τ).len ≤ 4*(L κ)^2*s := by
  have hl : 0 < L κ := by unfold L H; positivity
  have hp := norm_prob (fun i => (h.1 i).le) (positive_mass h.1)
  apply length_of_gain A τ Q _ (by positivity : 0 < 4*(L κ)^2*s) hp
  intro z hz bad
  let M := had A (trial A τ Q z (4*(L κ)^2*s)).F
  obtain ⟨pos,small⟩ := small_block hz hs hl h hb ht bad
  have w := heavy rule (vec M) hk hq pos _ small
  exact rewards hz hp (choose_prob rule M _ _) w

end GraphRegularity.Rule
