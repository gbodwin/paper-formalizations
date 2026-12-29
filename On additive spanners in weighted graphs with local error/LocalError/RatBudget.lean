import LocalError.SweepBill

namespace LocalError.TwoDP
open SimpleGraph Ordered Finset

def Fits (b : ℕ) (x : ℚ) : Prop := 0 ≤ x.num ∧ x.num ≤ (2:ℤ)^b ∧ (x.den:ℤ) ≤ 2^b

theorem fits_zero (b : ℕ) : Fits b 0 := by
  have h : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
  simp [Fits,h]

theorem Fits.mono {a b : ℕ} {x : ℚ} (hx : Fits a x) (h : a ≤ b) : Fits b x :=
  ⟨hx.1,hx.2.1.trans (pow_le_pow_right₀ (by decide) h),hx.2.2.trans (pow_le_pow_right₀ (by decide) h)⟩

theorem Fits.cross {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    0 ≤ x.num * y.den ∧ x.num * y.den ≤ (2:ℤ)^(a+b) := by
  rw [pow_add]
  exact ⟨mul_nonneg hx.1 (by positivity),mul_le_mul hx.2.1 hy.2.2 (by positivity) (by positivity)⟩

theorem Fits.add {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b+1) (x+y) := by
  have ha := hx.cross hy
  have hb := hy.cross hx
  rw [Nat.add_comm b a] at hb
  have hp := add_nonneg ha.1 hb.1
  unfold Fits
  rw [Rat.num_add,Rat.den_add,pow_succ]
  refine ⟨Int.ediv_nonneg hp (by positivity),(Int.ediv_le_self _ hp).trans ?_,?_⟩
  · rw [mul_two]
    exact add_le_add ha.2 hb.2
  apply le_trans (Int.ofNat_le.mpr (Nat.div_le_self _ _))
  rw [Int.natCast_mul,pow_add]
  exact (mul_le_mul hx.2.2 hy.2.2 (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (by decide))

theorem sum_bound {b : ℕ} {l : List ℚ} (h : ∀ x ∈ l, Fits b x) :
    Fits ((b+1)*l.length) l.sum := by
  induction l with
  | nil => exact fits_zero _
  | cons x l ih =>
    rw [List.sum_cons,List.length_cons,Nat.mul_succ,← Nat.add_assoc,
      Nat.add_comm ((b+1)*l.length) b]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {s t : V}
  {w : Sym2 V → ℚ} {b : ℕ}

theorem top_bound (hw : ∀ e, Fits b (w e)) (p : G.Walk s t) :
    Fits b (Ordered.top w p) := by
  unfold Ordered.top
  induction p.edges.toFinset using Finset.induction_on with
  | empty => simpa using fits_zero b
  | @insert e l he ih =>
    rw [fold_insert he]
    rcases le_total (w e) (l.fold max 0 w) with hh|hh
    · rwa [max_eq_right hh]
    rw [max_eq_left hh]
    exact hw e

theorem weight_bound {n : ℕ} (L : Table n)
    (hw : ∀ x ∈ L, Fits b x.2) (e) : Fits b (weight L e) := by
  unfold weight
  split
  · have h : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
    simp [Fits,h]
  next r hr => exact hw r (List.mem_of_find?_eq_some hr)

variable [Fintype V] [DecidableRel G.Adj] {B : Type} [LinearOrder B]
theorem operands {vs : List V} (hv : ∀ v, v ∈ vs) (hw : ∀ e, Fits b (w e))
    (rank : (v : V) → G.Walk v t → B) (h : ℕ) (hh : h+1 ≤ Fintype.card V-1)
    (p : G.Walk s t) (hp : p ∈ DP.options univ vs (TwoDP.sweep vs rank h).rows s 0) :
    Fits ((b+1)*(Fintype.card V-1)) (price w p) ∧ Fits b (Ordered.top w p) ∧
    ∀ l : List ℚ, l.Sublist (p.edges.map w) → Fits ((b+1)*(Fintype.card V-1)) l.sum := by
  have hl := (extend_short _ (sweep_work hv rank h).1 hp).trans hh
  have aux (l : List ℚ) (hs : l.Sublist (p.edges.map w)) :
      Fits ((b+1)*(Fintype.card V-1)) l.sum := by
    apply (sum_bound (b := b) ?_).mono
    · apply Nat.mul_le_mul_left
      exact hs.length_le.trans (by simpa using hl)
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (hs.subset hx)
    exact hw e
  exact ⟨aux _ (.refl _),top_bound hw p,aux⟩
end LocalError.TwoDP
