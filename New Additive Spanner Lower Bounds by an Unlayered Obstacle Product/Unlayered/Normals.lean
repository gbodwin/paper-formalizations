import Unlayered.Tangent
import Mathlib.Combinatorics.Pigeonhole

namespace Unlayered.Annulus
open Finset Chain
noncomputable section
variable {t : ℝ} {n i j : ℕ}

def size (t : ℝ) := ⌊t/100⌋₊
def f (n i : ℕ) := (select n i).1
def g (n i : ℕ) := (select n i).2
def shift (t : ℝ) (i : ℕ) :=
  ⌈(3*t/2 - (f (size t) i : ℝ)) / (g (size t) i : ℝ)⌉₊
def A (t : ℝ) (i : ℕ) := f (size t) i + shift t i * g (size t) i
def B (t : ℝ) (i : ℕ) := g (size t) i

theorem scale (ht : 1000 ≤ t) : t ≤ 200*(size t : ℝ) ∧ 100*(size t : ℝ) ≤ t := by
  unfold size
  constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ t/100),Nat.lt_floor_add_one (t/100)]

theorem admissible (ht : 1000 ≤ t) (hi : i < (codes (size t)).card) :
    shift t i < 3000 ∧ Normal t (A t i) (B t i) := by
  let a := f (size t) i
  let b := g (size t) i
  have h : (1 ≤ a ∧ a ≤ size t) ∧ (1 ≤ b ∧ b ≤ size t) ∧ a.Coprime b ∧ size t ≤ 8*b :=
    step_spec (selected hi).1
  obtain ⟨⟨_,ha⟩,⟨hb,hb'⟩,hc,hd⟩ := h
  have ha₁ : (a : ℝ) ≤ size t := by exact_mod_cast ha
  have hb₁ : (b : ℝ) ≤ size t := by exact_mod_cast hb'
  have hb₂ : 0 < (b : ℝ) := by exact_mod_cast hb
  have hb₃ : (size t : ℝ) ≤ 8*b := by exact_mod_cast hd
  obtain ⟨hl,hu⟩ := scale ht
  have hs : (3*t/2-a)/(b : ℝ) ≤ shift t i := Nat.le_ceil _
  have hs' : (shift t i : ℝ) < (3*t/2-a)/(b : ℝ)+1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hb₂.le)
  have h₁ := (div_le_iff₀ hb₂).mp hs
  have h₂ := (lt_div_iff₀ hb₂).mp (sub_lt_iff_lt_add.mpr hs')
  have h₃ : (shift t i : ℝ) < 3000 := by
    apply lt_of_mul_lt_mul_right _ hb₂.le
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have h₄ : (A t i : ℝ) = a + (shift t i : ℝ)*b := by simp [A,a,b]
  change shift t i < 3000 ∧ Normal t (A t i) b
  refine ⟨by exact_mod_cast h₃,by linarith,by linarith,by linarith,by linarith,?_⟩
  have h₅ := Nat.gcd_eq_gcd_ab a b
  rw [Nat.coprime_iff_gcd_eq_one.mp hc,Nat.cast_one] at h₅
  refine ⟨a.gcdA b,a.gcdB b-(shift t i : ℤ)*a.gcdA b,?_⟩
  change ((↑(a + shift t i*b) : ℤ))*_ + _ = _
  push_cast
  linarith only [h₅]

theorem determinant (hi : i < (codes n).card) (hj : j < (codes n).card)
    (h : i+65536 ≤ j) :
    f n i * g n j + 128 ≤ f n j * g n i := by
  have lower (k : ℕ) (hk : k < (codes n).card) :
      ranked n k * g n k ≤ 4*n^2*f n k := by
    rw [← (selected hk).2]
    exact Nat.div_mul_le_self ..
  have upper (k : ℕ) (hk : k < (codes n).card) :
      4*n^2*f n k < (ranked n k+1)*g n k := by
    rw [← (selected hk).2]
    exact (Nat.div_lt_iff_lt_mul (step_spec (selected hk).1).2.1.1).mp (Nat.lt_succ_self _)
  have hs : ranked n i + 262144 ≤ ranked n j := by
    have := distance hj (show i ≤ j by omega)
    omega
  have h₁ : n ≤ 8*g n i := (step_spec (selected hi).1).2.2.2
  have h₂ : n ≤ 8*g n j := (step_spec (selected hj).1).2.2.2
  have hp : 0 < n := by
    have := (step_spec (selected hi).1).1;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*n^2 by positivity)
  linarith only [Nat.mul_le_mul_right (g n j) (upper i hi).le,
    Nat.mul_le_mul_right (g n i) (lower j hj),Nat.mul_le_mul_right (g n i*g n j) hs,
    Nat.mul_le_mul h₁ h₂,Nat.zero_le (g n i*g n j)]

def bucket (t : ℝ) (i : ℕ) := (shift t i,i%65536)


theorem spaced (hi : i < (codes (size t)).card) (hj : j < (codes (size t)).card)
    (hlt : i < j) (he : bucket t i = bucket t j) :
    A t i * B t j + 128 ≤ A t j * B t i := by
  obtain ⟨he,hm⟩ := Prod.mk.inj he
  have hs : i+65536 ≤ j := by omega
  unfold A B
  rw [he]
  linarith only [determinant hi hj hs]

theorem largest (T : Finset ℕ) (U : Finset (ℕ × ℕ)) (k : ℕ → ℕ × ℕ)
    (hm : ∀ i ∈ T, k i ∈ U) (hn : U.Nonempty) :
    ∃ b, T.card ≤ U.card * (T.filter fun i => k i = b).card := by
  let fiber := fun z => T.filter fun i => k i = z
  obtain ⟨b,_,hb⟩ := exists_max_image U (fun z => (fiber z).card) hn
  have hs : T ⊆ U.biUnion fiber :=
    fun i hi => mem_biUnion.mpr ⟨k i,hm i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum hb))
  rw [sum_const,smul_eq_mul] at hc
  exact ⟨b,hc⟩

theorem group_aux (ht : 1000 ≤ t) (m r : ℕ) (hm₀ : m = 3000) (hr₀ : r = 65536) :
    ∃ S : Finset ℕ, t^2 ≤ 63000000000000*(S.card : ℝ) ∧
      (∀ i ∈ S, Normal t (A t i) (B t i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → A t i*B t j+128 ≤ A t j*B t i := by
  let T := range (codes (size t)).card
  let allowed := range m ×ˢ range r
  have hm (i : ℕ) (hi : i ∈ T) : bucket t i ∈ allowed := by
    unfold allowed bucket
    rw [mem_product,mem_range,mem_range,hm₀,hr₀]
    exact ⟨(admissible ht (mem_range.mp hi)).1,Nat.mod_lt i (by decide)⟩
  have hn : allowed.Nonempty := by
    refine ⟨(0,0),?_⟩
    unfold allowed
    rw [mem_product,mem_range,mem_range,hm₀,hr₀]
    exact ⟨by decide,by decide⟩
  let fiber := fun k => T.filter fun i => bucket t i = k
  obtain ⟨b,hc⟩ := largest T allowed (bucket t) hm hn
  unfold allowed at hc
  rw [card_product,card_range m,card_range r] at hc
  have he : (size t)^2 ≤ 8*T.card := by
    rw [show T = range (codes (size t)).card from rfl,card_range,codes,card_image_of_injOn (code_inj _)]
    exact large _
  have h₁ : (size t : ℝ)^2 ≤ 8*(T.card : ℝ) := by exact_mod_cast he
  have h₂ : (T.card : ℝ) ≤ ↑(m*r*(fiber b).card) := Nat.cast_le.mpr hc
  rw [Nat.cast_mul,Nat.cast_mul,hm₀,hr₀,Nat.cast_ofNat,Nat.cast_ofNat] at h₂
  refine ⟨fiber b,?_,fun i hi => (admissible ht (mem_range.mp (mem_filter.mp hi).1)).2,?_⟩
  · linarith only [h₁,h₂,pow_le_pow_left₀ (by linarith : 0 ≤ t) (scale ht).1 2,
      Nat.cast_nonneg (α := ℝ) (fiber b).card]
  · intro i hi j hj hlt
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact spaced (mem_range.mp hi) (mem_range.mp hj) hlt (hi'.trans hj'.symm)

theorem group (ht : 1000 ≤ t) :
    ∃ S : Finset ℕ, t^2 ≤ 63000000000000*(S.card : ℝ) ∧
      (∀ i ∈ S, Normal t (A t i) (B t i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → A t i*B t j+128 ≤ A t j*B t i :=
  group_aux ht 3000 65536 rfl rfl
end
end Unlayered.Annulus
