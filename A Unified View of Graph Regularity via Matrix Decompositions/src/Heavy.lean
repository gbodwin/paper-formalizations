import Rare
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open Learn Appendix Quad
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem pieces (M : Mat V) (C : Cut V) (S : V → Bool) :
    ∃ X Y Z : Cut V, (∀ i, X.1 i → S i) ∧ (∀ i, Y.2 i → S i) ∧ apart S Z ∧
    rect M C = rect M X + rect M Y + rect M Z := by
  let r := fun i => C.1 i && !S i
  refine ⟨(fun i => C.1 i && S i,C.2),(r,fun i => C.2 i && S i),
    (r,fun i => C.2 i && !S i),by simp,by simp,?_,?_⟩
  · intro p hp
    simp [inside,r] at hp
    exact ⟨hp.1.2,hp.2.2⟩
  · unfold rect
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    cases h : S p.1 <;> cases g : S p.2 <;> simp [inside,r,h,g]

theorem heavy {M : Mat V} (vec : VectorEstimate M)
    {Q : Mat V → Cut V} {κ : ℕ} (hk : 0 < κ) (hq : Oracle.Guarantee Q κ)
    (pos : 0 < total M) (S : V → Bool)
    (apart_bound : ∀ C, apart S C → 2*|rect M C| ≤ total M) :
    4 ≤ (L κ:ℝ) * vol (certificate Q κ M) S := by
  let w := certificate Q κ M
  have hw : Prob w := choose_prob M _ _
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
    have cert := certificate_bound vec hk hq pp g X (show 0 ≤ 4*h by positivity) zero_le_one
    have m := (mul_le_mul_of_nonneg_left (vol_mono hw sx) (sq_nonneg (4*h))).trans_lt lo
    have n := vol_one hw X.2
    have a : (4*h)^2 * vol w X.1 + 1^2 * vol w X.2 < 2 := by linarith
    have b := mul_lt_mul_of_pos_left a (mul_pos hp gp)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [cert,b]
  have ltY : 4*|rect M Y| < G := by
    have cert := certificate_bound vec hk hq pp g Y zero_le_one (show 0 ≤ 4*h by positivity)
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

theorem rewards {z p w : V → ℝ} (hz : Prob z) (hp : Prob p) (hw : Prob w)
    {l : ℕ} (h : 4 ≤ (l:ℝ) * vol w (rare p (weights z) l)) :
    let a := fun i => (⌊w i / weights z i⌋₊:ℝ)
    (∀ i, 0 ≤ a i ∧ a i ≤ Fintype.card V) ∧ 2 ≤ ev p a - ev z a := by
  intro a
  have he := weights_pos hz
  have div (i) := div_nonneg (hw.1 i) (he i).le
  have cap (i) : a i * weights z i ≤ w i := (le_div_iff₀ (he i)).mp (Nat.floor_le (div i))
  have ann (i) : 0 ≤ a i := by unfold a; positivity
  have sumz : ev z a ≤ 1 := by
    apply le_trans _ hw.2.le
    apply sum_le_sum
    intro i _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (unif_prob.1 i)) (ann i)).trans (cap i)
  have sump : l * vol w (rare p (weights z) l) ≤ ev p a + 1 := by
    rw [← hp.2,ev,vol,mass,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      have gt : l * weights z i < p i := of_decide_eq_true hi
      have f : w i / weights z i < a i + 1 := Nat.lt_floor_add_one _
      have le := (lt_div_iff₀ (he i)).mp (show (l:ℝ) < p i / weights z i from
        (lt_div_iff₀ (he i)).mpr gt)
      have m := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (he i)).mp f).le (Nat.cast_nonneg l)
      linarith only [m,mul_le_mul_of_nonneg_left le.le (add_nonneg (ann i) zero_le_one)]
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg (hp.1 _) (ann i)) (hp.1 _)
  refine ⟨fun i => ⟨ann i,?_⟩,by linarith only [sumz,sump,h]⟩
  have on : w i ≤ 1 := (single_le_sum (f := w) (fun k _ => hw.1 k) (mem_univ i)).trans_eq hw.2
  have u : a i * unif V i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hz.1 i)) (ann i)).trans ((cap i).trans on)
  rw [unif,mul_one_div,div_le_iff₀ (by positivity),one_mul] at u
  exact u

end GraphRegularity.Algorithmic
