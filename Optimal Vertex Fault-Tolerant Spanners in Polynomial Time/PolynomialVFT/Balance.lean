import PolynomialVFT.Polynomial
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable {I R A : Type} [Fintype V] [Fintype I] [Fintype R] [Fintype A]

def Balanced (h : I → V → R) (f : ℕ) :=
  ∀ i y, f * count (fun x => h i x = y) ≤ 2*Fintype.card V

def bucketSets (h : I → V → R) (j : I × R × R) :=
  if j.2.1 ≠ j.2.2 then pair h j else ∅

omit [DecidableEq V] [Fintype R] [Fintype I] in
theorem uncap {h : I → V → R} {f : ℕ} (hb : Balanced h f) :
    sets h f = bucketSets h := by
  funext j
  have ht : f * (pair h j).card ≤ 20 * Fintype.card V := by
    have ho := count_or (fun x => h j.1 x = j.2.1) (fun x => h j.1 x = j.2.2)
    rw [count_def (fun x => h j.1 x = j.2.1 ∨ h j.1 x = j.2.2)] at ho
    unfold pair
    nlinarith only [Nat.mul_le_mul_left f ho,hb j.1 j.2.1,hb j.1 j.2.2,
      Nat.zero_le (Fintype.card V)]
  simp [sets,bucketSets,ht]

omit [DecidableEq V] [Fintype R] [Fintype I] in
theorem balanced_offset [AddGroup R] (split : V ↪ A × R) (g : I → A → R)
    (f : ℕ) (hs : f*Fintype.card A ≤ 2*Fintype.card V) :
    Balanced (fun i x => g i (split x).1 + (split x).2) f := by
  intro i y
  apply le_trans _ hs
  apply Nat.mul_le_mul_left
  rw [← card_univ]
  apply card_le_card_of_injOn (fun x => (split x).1)
  · exact fun _ _ => mem_univ _
  · intro x hx z hz he
    have hx' := (mem_filter.mp hx).2
    have hz' := (mem_filter.mp hz).2
    dsimp only at he hx' hz'
    rw [he] at hx'
    exact split.injective (Prod.ext he (add_left_cancel (hx'.trans hz'.symm)))

abbrev Groups (V : Type) [Fintype V] (q : ℕ) := Fin (Fintype.card V / q + 1)

def partition (V : Type) [Fintype V] (q : ℕ) [NeZero q] : V ↪ Groups V q × ZMod q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ (NeZero.pos q)).le))

omit [DecidableEq V] in
theorem group_bound {q f : ℕ} (hn : f ≤ Fintype.card V) (hq : f ≤ q) :
    f*Fintype.card (Groups V q) ≤ 2*Fintype.card V := by
  rw [Fintype.card_fin]
  nlinarith [Nat.mul_div_le (Fintype.card V) q,
    Nat.mul_le_mul_right (Fintype.card V / q) hq]

variable {p q : ℕ} [Fact p.Prime]

def shrink (q : ℕ) (z : ZMod p) : ZMod q := z.val

theorem fibers (y : ZMod q) :
    count (fun x : ZMod p => shrink q x = y) ≤ p/q + 1 := by
  rw [count_def,← Fintype.card_fin (p/q+1), ← card_univ]
  apply card_le_card_of_injOn (fun x : ZMod p =>
    (⟨x.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right (x.val_lt.le))⟩ : Fin (p/q+1)))
  · exact fun _ _ => mem_univ _
  · intro a ha b hb he
    have h1 : shrink q a = shrink q b := ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
    have h2 := congrArg ZMod.val h1
    simp only [shrink,ZMod.val_natCast] at h2
    have h3 : a.val/q = b.val/q := congrArg Fin.val he
    apply ZMod.val_injective
    rw [← Nat.div_add_mod a.val q,h2,h3,Nat.div_add_mod]

def affine (r : ZMod p × ZMod p) (z : ZMod p) := r.1*z + r.2

theorem pair_independent (x y : ZMod p) (hne : x ≠ y) :
    Function.Injective (fun r => (affine r x, affine r y)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simp only [affine,Prod.mk.injEq] at he
  have h : a*(x-y) = c*(x-y) := by
    calc
      _ = (a*x+b)-(a*y+b) := by ring
      _ = (c*x+d)-(c*y+d) := by rw [he.1,he.2]
      _ = _ := by ring
  have h' := mul_right_cancel₀ (sub_ne_zero.mpr hne) h
  subst c
  exact Prod.ext rfl (add_left_cancel he.1)

theorem conditioned (x y : ZMod p) (hne : x ≠ y) (s t : ZMod q) :
    count (fun r => shrink q (affine r x) + s = shrink q (affine r y) + t) ≤
      p * (p/q+1) := by
  let P := fun z : ZMod p × ZMod p => shrink q z.1 + s = shrink q z.2 + t
  have h : count P ≤ p * (p/q+1) := by
    rw [count_prod]
    apply le_trans (b := ∑ _ : ZMod p, (p/q+1))
    · apply sum_le_sum
      intro z _
      exact (count_mono (fun a (ha : P (z,a)) =>
        (eq_sub_iff_add_eq.mpr ha.symm : shrink q a = shrink q z + s - t))).trans (fibers _)
    · simp [ZMod.card]
  apply le_trans _ h
  rw [count_def,count_def]
  apply card_le_card_of_injOn (fun r => (affine r x,affine r y))
  · exact fun _ ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · exact (pair_independent x y hne).injOn

end PolynomialVFT
