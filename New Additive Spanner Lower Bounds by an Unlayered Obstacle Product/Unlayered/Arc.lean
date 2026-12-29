import Unlayered.Angles
namespace Unlayered.Annulus
open Finset
open scoped Classical
noncomputable section

/-- Explicit joint growth thresholds for the angular stripe selection. -/
structure Scale (t : ℝ) (c β : ℕ) : Prop where
  large : 1000 ≤ t
  many : 10000 ≤ c
  pos : 0 < β
  lower : 1000000000000000*(c : ℝ)^6*β ≤ t^2
  upper : t^2 ≤ 2000000000000000*(c : ℝ)^6*β

variable {t : ℝ} {c β : ℕ}

def bin (c : ℕ) (p : Point) := ⌊angle p * (c : ℝ)^5⌋₊

structure Arc (t : ℝ) (c β : ℕ) where
  points : Finset Point
  enough : 2*c*β ≤ points.card
  fits : ∀ p ∈ points, Suitable t p
  spaced : ∀ p ∈ points, ∀ q ∈ points, p ≠ q → 6/t^2 ≤ |angle p - angle q|
  slopes : ∀ p ∈ points, ∀ q ∈ points, p ≠ q → 24/t^2 ≤ |slope p - slope q|
  same : ∀ p ∈ points, ∀ q ∈ points, bin c p = bin c q

theorem arc (h : Scale t c β) : Nonempty (Arc t c β) := by
  obtain ⟨W,hw⟩ := shell h.large
  have hc : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by have := h.many;omega)
  have hb : 0 < (β : ℝ) := by exact_mod_cast h.pos
  have hm (p : Point) (hp : p ∈ W) : bin c p ∈ range (c^5+1) := by
    have ha : angle p ≤ 1 := by linarith [(hw.fits p hp).angle_range.2,Real.pi_le_four]
    rw [mem_range,Nat.lt_succ_iff]
    have hs := Nat.floor_mono (mul_le_mul_of_nonneg_right ha (show 0 ≤ (c : ℝ)^5 by positivity))
    rw [one_mul,← Nat.cast_pow,Nat.floor_natCast] at hs
    simpa [bin] using hs
  have hn : (range (c^5+1)).card * (2*c*β) < W.card := by
    rw [card_range]
    have he : 1 ≤ (c : ℝ)^5 := one_le_pow₀ hc
    have hd := mul_le_mul_of_nonneg_right he (show 0 ≤ (c : ℝ)*β by positivity)
    have hp : 0 < (c : ℝ)*β := mul_pos (by linarith) hb
    have hh : ((c : ℝ)^5+1)*(2*(c : ℝ)*β) < W.card := by
      linarith only [hd,hp,h.lower,hw.count]
    exact_mod_cast hh
  obtain ⟨k,_,hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hn
  refine ⟨⟨_,hk.le,fun p hp => hw.fits p (mem_filter.mp hp).1,
    fun _ hp _ hq => hw.angular (mem_filter.mp hp).1 (mem_filter.mp hq).1,
    fun _ hp _ hq => hw.separated _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1,
    fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm⟩⟩

namespace Arc
variable (U : Arc t c β)

theorem narrow (hc : 0 < c) {p q : Point} (hp : p ∈ U.points) (hq : q ∈ U.points) :
    |angle p-angle q| ≤ 1/(c : ℝ)^5 := by
  have bound (p : Point) (hp : p ∈ U.points) :
      (bin c p : ℝ) ≤ angle p * (c : ℝ)^5 ∧ angle p * (c : ℝ)^5 < (bin c p : ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg (U.fits p hp).angle_range.1 (by positivity)),Nat.lt_floor_add_one _⟩
  have h := bound p hp
  rw [U.same p hp q hq] at h
  rw [le_div_iff₀ (by positivity),← abs_of_nonneg (by positivity : 0 ≤ (c : ℝ)^5),
    ← abs_mul,abs_le]
  constructor <;> linarith only [h,bound q hq]

def angles := U.points.image angle

theorem amount (ht : 0 < t) : 2*c*β ≤ U.angles.card := by
  have hinj : Set.InjOn angle U.points := by
    intro p hp q hq he
    by_contra hne
    have h := U.spaced p hp q hq hne
    rw [he,sub_self,abs_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  rw [angles,card_image_of_injOn hinj]
  exact U.enough

def sorted := U.angles.orderEmbOfFin rfl
theorem preimage (i : Fin U.angles.card) : ∃ p ∈ U.points, angle p = U.sorted i :=
  mem_image.mp (orderEmbOfFin_mem U.angles rfl i)
def point (i : Fin U.angles.card) := (U.preimage i).choose
theorem spec (i : Fin U.angles.card) : U.point i ∈ U.points ∧ angle (U.point i) = U.sorted i :=
  (U.preimage i).choose_spec

theorem step {i j : Fin U.angles.card} (h : i < j) :
    6/t^2 ≤ U.sorted j-U.sorted i := by
  obtain ⟨hi,hai⟩ := U.spec i
  obtain ⟨hj,haj⟩ := U.spec j
  have he : U.sorted i < U.sorted j := U.sorted.strictMono h
  have hn : U.point j ≠ U.point i := by
    intro eq
    rw [eq,hai] at haj
    exact he.ne haj
  have hs := U.spaced _ hj _ hi hn
  rwa [hai,haj,abs_of_nonneg (sub_nonneg.mpr he.le)] at hs

theorem spacing {i j : ℕ} (hi : i < U.angles.card) (hj : j < U.angles.card) (h : i ≤ j) :
    ((j : ℝ)-i)*(6/t^2) ≤ U.sorted ⟨j,hj⟩-U.sorted ⟨i,hi⟩ := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hk : k < U.angles.card := by omega
    have hs := U.step (show (⟨k,hk⟩ : Fin U.angles.card) < ⟨k+1,hj⟩ from Nat.lt_succ_self k)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hs,ih hk]
end Arc
end
end Unlayered.Annulus
