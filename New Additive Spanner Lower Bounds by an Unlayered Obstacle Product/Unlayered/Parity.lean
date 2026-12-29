import Unlayered.Exact
namespace Unlayered.Grid
open SimpleGraph Finset
open scoped Classical ENat

variable {w h r : ℕ} {W : Finset Vec}

theorem parity (ho : ∀ v ∈ W, (2 : ℤ) ∣ v.1 - 1)
    {s t : Cell w h} (p : (graph w h r W).Walk s t) :
    (2 : ℤ) ∣ x t - x s - p.length := by
  induction p with
  | nil => simp
  | @cons a b t e p ih =>
    have he : (2 : ℤ) ∣ x b - x a - 1 := by
      rcases generated e with hf|hb
      · exact ho _ hf
      · have hh : (2 : ℤ) ∣ x a - x b - 1 := ho _ hb
        omega
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem one_exact (ho : ∀ v ∈ W, (2 : ℤ) ∣ v.1 - 1)
    {H : SimpleGraph (Cell w h)} {P : Finset (Cell w h × Cell w h)}
    (ha : PairwiseAdditive (graph w h r W) H P 1) :
    PairwiseAdditive (graph w h r W) H P 0 := by
  refine ⟨ha.1,?_⟩
  rintro ⟨s,t⟩ hmem
  simp only [Nat.cast_zero,add_zero]
  by_cases ht : (graph w h r W).edist s t = ⊤
  · rw [ht]; exact le_top
  obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top ht
  have h₁ : H.edist s t ≤ (graph w h r W).edist s t + ((1 : ℕ) : ℕ∞) := ha.2 _ hmem
  rw [← hp,← ENat.natCast_add] at h₁
  obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top (h₁.trans_lt (ENat.natCast_lt_top _)).ne
  have h₂ := ENat.natCast_le_natCast.mp (hq.le.trans h₁)
  have h₃ := parity ho (q.mapLe ha.1)
  rw [Walk.length_mapLe] at h₃
  have h₄ := parity ho p
  rw [← hq, ← hp, ENat.natCast_le_natCast]
  omega

namespace Odd
open InnerGrid Inner Base
def dirs (c : ℕ) := univ.image (fun i : Fin c => vec (2*c) ⟨2*i.val,by omega⟩)

theorem card (c : ℕ) : (dirs c).card = c := by
  rw [dirs,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  have he := congrArg Fin.val (vec_inj _ h)
  apply Fin.ext
  simp only at he
  omega

theorem subset (c : ℕ) : (dirs c : Set Vec) ⊆ (InnerGrid.W (2*c) : Set Vec) := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem odd (c : ℕ) : ∀ v ∈ dirs c, (2 : ℤ) ∣ v.1 - 1 := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have he : (2 : ℤ) ∣ (2*(c : ℤ))^102 := dvd_pow (by omega) (by decide : 102 ≠ 0)
  simp only [vec,X,Nat.cast_mul,Nat.cast_ofNat]
  omega

theorem thin (c : ℕ) (hg : Conditions w h r (InnerGrid.W (2*c))) : Conditions w h r (dirs c) := by
  refine ⟨hg.wide,fun v hv => hg.shape v (subset c hv),?_⟩
  intro v hv n u f hu
  exact hg.convex v (subset c hv) n u f (fun j => subset c (hu j))

end Odd
open InnerGrid in
/-- Special case k = 1 of Theorem 4 using an odd-direction subfamily. -/
theorem one_lower (p : ℕ → ℕ) (hp : SuperRoot p) (hcap : ∀ n, p n ≤ n*n)
    (b N : ℕ) :
    ∃ (V : Type) (_ : Fintype V), N ≤ Fintype.card V ∧
      ∃ (G : SimpleGraph V) (P : Finset (V × V)), P.card = p (Fintype.card V) ∧
        ∀ H : SimpleGraph V, (edges H).card ≤ b * Fintype.card V → ¬ PairwiseAdditive G H P 1 := by
  let d := 8*(b+1)
  let c := 2*d
  have hc : 2 ≤ c := by unfold c d; omega
  have he : 2 ∣ c := by unfold c d; omega
  let r := c^102
  have er : 2 ∣ r := dvd_pow he (by decide : 102 ≠ 0)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK⟩ := widths hc he
  obtain ⟨M,hM⟩ := hp ((r*d)^2)
  obtain ⟨w,h,hh,_,hh',ha,hw,hg₀,_⟩ := hK (K+M+N+1) (by omega)
  have hg := Odd.thin d hg₀
  have hw' : 0 < w := by unfold r at hr; omega
  have hwh : h ≤ w := by
    have h₂ : 4 ≤ c^100 :=
      le_trans (by nlinarith : 4 ≤ c^2) (Nat.pow_le_pow_right (by omega) (by decide))
    have := Nat.mul_le_mul_left h h₂
    omega
  let n := w*h
  have hn : h ≤ n := by simpa [n] using Nat.mul_le_mul_right h hw'
  have hnp : 0 < n := by omega
  have hs : (pairs hg).card ≤ p n := by
    have hu : (pairs hg).card ≤ r*d*h := by
      rw [pair_count,Odd.card]
      have hl := Nat.mul_le_mul (show c^102/2 ≤ r by unfold r; omega)
        (show h/2 ≤ h by omega)
      exact (Nat.mul_le_mul_right d hl).trans (by rw [mul_right_comm])
    have hu' := (Nat.pow_le_pow_left hu 2).trans_eq (mul_pow (r*d) h 2)
    have hsq : h^2 ≤ n := by rw [pow_two]; exact Nat.mul_le_mul_right h hwh
    have hlt := (hu'.trans (Nat.mul_le_mul_left _ hsq)).trans_lt (hM n (by omega))
    by_contra! ht
    exact hlt.not_ge (Nat.pow_le_pow_left ht.le 2)
  have hn' : Fintype.card (Cell w h) = n := size w h
  obtain ⟨P,hP,_,hP'⟩ := exists_subsuperset_card_eq (subset_univ (pairs hg)) hs
    (by simpa only [card_univ,Fintype.card_prod,hn'] using hcap n)
  refine ⟨Cell w h,inferInstance,by omega,graph w h r (Odd.dirs d),P,by rwa [hn'],?_⟩
  intro H he' hadd
  have hG := exact_forces hg H (one_exact (Odd.odd d) (monotonePairs hadd hP le_rfl))
  rw [hG,hn'] at he'
  have hd := density hg er hh' hr
  rw [Odd.card] at hd
  change n*d ≤ _ at hd
  unfold d at hd
  change _ ≤ b*n at he'
  change n*(8*(b+1)) ≤ 8 * (edges (graph w h r (Odd.dirs d))).card at hd
  have bad := hd.trans (Nat.mul_le_mul_left 8 he')
  linarith only [bad, hnp]

end Unlayered.Grid
