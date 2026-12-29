import Unlayered.Angles
import Mathlib.Data.Int.Interval
namespace Unlayered.LatticeAudit
open Annulus Finset
noncomputable section

theorem count_obstructions :
    (4:ℕ)*(1+2) > 8 ∧ (3:ℤ)^2+4^2 = 5^2 ∧ (5:ℤ) < 3+4 := by decide

theorem short_vectors (S : Finset Point) (m : ℝ) (hm : 0 ≤ m)
    (hs : ∀ p ∈ S, p ≠ 0 ∧ length p ≤ m) : (S.card : ℝ) ≤ 8*m^2 := by
  let n := ⌊m⌋
  let I := Icc (-n) n
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hm
  have hz : (0 : Point) ∈ I ×ˢ I := by
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by change -n ≤ 0;omega,hn⟩,mem_Icc.mpr ⟨by change -n ≤ 0;omega,hn⟩⟩
  have sub : S ⊆ (I ×ˢ I).erase (0 : Point) := by
    intro p hp
    obtain ⟨hne,h⟩ := hs p hp
    have hq := pow_le_pow_left₀ (show 0 ≤ length p from Real.sqrt_nonneg _) h 2
    rw [sq_length] at hq
    have bd (x : ℤ) (hx : (x : ℝ)^2 ≤ m^2) : x ∈ I := by
      have h1 : x ≤ n := Int.le_floor.mpr (by nlinarith)
      have h2 : -x ≤ n := Int.le_floor.mpr (by push_cast;nlinarith)
      exact mem_Icc.mpr ⟨by omega,h1⟩
    exact mem_erase.mpr ⟨hne,mem_product.mpr ⟨bd _ (by nlinarith [sq_nonneg (p.2 : ℝ)]),
      bd _ (by nlinarith [sq_nonneg (p.1 : ℝ)])⟩⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hz,card_product,show I.card = 2*n.toNat+1 by rw [show I = Icc (-n) n from rfl,Int.card_Icc];omega] at h
  have hc : S.card ≤ 8*n.toNat^2 := by
    apply h.trans
    rw [Nat.sub_le_iff_le_add]
    cases n.toNat <;> nlinarith
  have he : (n.toNat : ℝ) ≤ m := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]; exact Int.floor_le _
  exact (show (S.card : ℝ) ≤ 8*(n.toNat : ℝ)^2 by exact_mod_cast hc).trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n.toNat])

theorem short_differences {ι : Type*} (S : Finset ι) (f : ι → Point) (hf : Set.InjOn f S)
    (α t : ℝ) (ha : 0 ≤ α) (ht : 0 ≤ t)
    (h : ∀ i ∈ S, f i ≠ 0 ∧ length (f i) ≤ Real.sqrt α * t/4) :
    (S.card : ℝ) ≤ α*t^2/2 := by
  have e := short_vectors (S.image f) (Real.sqrt α * t/4) (by positivity)
    (by intro p hp;obtain ⟨i,hi,rfl⟩ := mem_image.mp hp;exact h i hi)
  rw [card_image_of_injOn hf,div_pow,mul_pow,Real.sq_sqrt ha] at e
  linarith

theorem cyclic_signs :
    length (4,3) = 5 ∧ length (3,4) = 5 ∧ (3:ℤ)-4 < 0 ∧ (0:ℤ) < 4-3 := by
  norm_num [length];rw [show (25:ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5)]

theorem radial_step {p q : Point} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (h : p.1 < q.1) (k : p.2 < q.2) : length p + 1 ≤ length q := by
  have ha : (p.1 : ℝ)+1 ≤ q.1 := by exact_mod_cast (show p.1+1 ≤ q.1 by omega)
  have hb : (p.2 : ℝ)+1 ≤ q.2 := by exact_mod_cast (show p.2+1 ≤ q.2 by omega)
  have h₁ : (0:ℝ) ≤ p.1 := by exact_mod_cast hx
  have h₂ : (0:ℝ) ≤ p.2 := by exact_mod_cast hy
  have hp := sq_length p
  have hu : length p ≤ (p.1 : ℝ)+p.2 := by nlinarith
  have hn : 0 ≤ length q := Real.sqrt_nonneg _
  nlinarith [sq_length q,pow_le_pow_left₀ (by linarith) ha 2,pow_le_pow_left₀ (by linarith) hb 2]

theorem ordered_signs {p q : Point} (hp : 0 < p.1 ∧ 0 ≤ p.2) (hq : 0 < q.1 ∧ 0 ≤ q.2)
    (h : |length p - length q| < 1) (a : angle p < angle q) :
    q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  rw [angle,angle,Real.arctan_lt_arctan_iff] at a
  unfold Annulus.slope at a
  rw [
    div_lt_div_iff₀ (by exact_mod_cast hp.1) (by exact_mod_cast hq.1)] at a
  have e : p.2*q.1 < q.2*p.1 := by exact_mod_cast a
  obtain ⟨l,r⟩ := abs_lt.mp h
  constructor
  · by_contra! x
    have y : p.2 < q.2 := by nlinarith [hp.2,hp.1]
    linarith only [l,radial_step hp.1.le hp.2 x y]
  · by_contra! y
    have x : q.1 < p.1 := by nlinarith [hq.2,hq.1]
    linarith only [r,radial_step hq.1.le hq.2 x y]

theorem skipped_gap {p q r : Point} (hx : r.1 ≤ q.1 ∧ q.1 ≤ p.1)
    (hy : p.2 ≤ q.2 ∧ q.2 ≤ r.2) : length (q-p) ≤ length (r-p) := by
  apply Real.sqrt_le_sqrt
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  have a : (r.1 : ℝ) ≤ q.1 := by exact_mod_cast hx.1
  have b : (q.1 : ℝ) ≤ p.1 := by exact_mod_cast hx.2
  have d : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hy.1
  have e : (q.2 : ℝ) ≤ r.2 := by exact_mod_cast hy.2
  nlinarith
end
end Unlayered.LatticeAudit
