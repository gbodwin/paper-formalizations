import PolynomialVFT.Program
noncomputable section
namespace PolynomialVFT
namespace Separate
open Finset
attribute [local instance] Classical.propDecidable
variable {q m B : ℕ} [NeZero q] {I : Type} [Fintype I] {V : Type} [Fintype V]


abbrev Word (m q : ℕ) := Fin m → ZMod q

theorem words : Fintype.card (Word m q) = q^m := by
  simp [Word,ZMod.card]

/-- Replacing one constrained digit by an arbitrary symbol is injective
when a different digit fixes its original value. -/
theorem word_bound {i j : Fin m} (hne : i ≠ j) (s t : ZMod q) :
    q*count (fun w : Word m q => w i + s = w j + t) ≤ Fintype.card (Word m q) := by
  let U := univ.filter (fun w : Word m q => w i + s = w j + t)
  have hc : count (fun w : Word m q => w i + s = w j + t) = U.card := by
    unfold count U; congr!
  rw [hc,← card_univ]
  conv => lhs; lhs; rw [← ZMod.card q,← card_univ]
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => Function.update z.2 i z.1)
  · exact fun _ _ => mem_univ _
  rintro ⟨a,x⟩ hx ⟨b,y⟩ hy he
  have ht := congrFun he i
  have hj := congrFun he j
  simp only [Function.update_self] at ht
  simp only [Function.update_of_ne hne.symm] at hj
  have hx' : x i + s = x j + t := (mem_filter.mp (mem_product.mp hx).2).2
  have hy' : y i + s = y j + t := (mem_filter.mp (mem_product.mp hy).2).2
  refine Prod.ext ht (funext fun k => ?_)
  by_cases h : k = i
  · subst k
    exact add_right_cancel (hx'.trans ((congrArg (· + t) hj).trans hy'.symm))
  · simpa only [Function.update_of_ne h] using congrFun he k

def Good (h : I → V → ZMod q) (B : ℕ) :=
  ∀ x y, x ≠ y → B*q*count (fun i => h i x = h i y) ≤ (B+1)*Fintype.card I

def Local (rank : V ≃ Fin (Fintype.card V)) (h : I → V → ZMod q) :=
  ∀ i x y, (rank x).val/q = (rank y).val/q → h i x = h i y → x = y

theorem low_eq (rank : V ≃ Fin (Fintype.card V)) {x y : V}
    (h : (rank x).val/q = (rank y).val/q)
    (he : ((rank x).val : ZMod q) = ((rank y).val : ZMod q)) : x = y :=
  (blocks rank q).injective (Prod.ext (Fin.ext h) he)

omit [Fintype I] in
theorem local_bound {rank : V ≃ Fin (Fintype.card V)} {h : I → V → ZMod q}
    (hl : Local rank h) (i : I) (y : ZMod q) :
    count (fun x => h i x = y) ≤ Fintype.card V/q + 1 := by
  rw [count_def,← Fintype.card_fin (Fintype.card V/q+1),← card_univ]
  apply card_le_card_of_injOn (fun x => (blocks rank q x).1)
  · exact fun _ _ => mem_univ _
  intro x hx z hz he
  exact hl i x z (congrArg Fin.val he)
    ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)

omit [NeZero q] in
theorem good_exact {x : ℕ} (B : ℕ) (h : q*x ≤ Fintype.card I) :
    B*q*x ≤ (B+1)*Fintype.card I := by
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left B h).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

def Family (rank : V ≃ Fin (Fintype.card V)) (q : ℕ) [NeZero q] (B M : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (h : J → V → ZMod q),
    0 < Fintype.card J ∧ Fintype.card J ≤ M ∧ Function.Injective h ∧ Good h B ∧
    (∀ i y, count (fun x => h i x = y) ≤ Fintype.card V/q+1) ∧ ∀ i, Quick rank B M (h i)
end Separate
end PolynomialVFT
