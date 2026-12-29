import PolynomialVFT.Theorem52
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

namespace FieldDomain
open Polynomial
variable {q d : ℕ} [NeZero q] {K : Type} [Field K]

def code (e : ZMod q ≃ K) (d x : ℕ) : (Fin d → K) × K :=
  (e ∘ digits q d (x/q),e (x : ZMod q))

omit [Field K] in
theorem first (e : ZMod q ≃ K) {x y : ℕ}
    (hx : x < q^(d+1)) (hy : y < q^(d+1)) (he : (code e d x).1 = (code e d y).1) :
    x/q = y/q := by
  rw [pow_succ] at hx hy
  apply digits_injective (NeZero.pos q) d ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hx)
    ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hy)
  exact funext fun i => e.injective (congrFun he i)

omit [NeZero q] [Field K] in
theorem second (e : ZMod q ≃ K) {x y : ℕ}
    (hm : x/q = y/q) (he : (code e d x).2 = (code e d y).2) : x = y := by
  have hh : (x : ZMod q) = (y : ZMod q) := e.injective he
  have hv := congrArg ZMod.val hh
  simp only [ZMod.val_natCast] at hv
  rw [← Nat.div_add_mod x q,hm,hv,Nat.div_add_mod]

omit [Field K] in
theorem inject (e : ZMod q ≃ K) {x y : ℕ}
    (hx : x < q^(d+1)) (hy : y < q^(d+1)) (he : code e d x = code e d y) : x = y :=
  second e (first e hx hy (congrArg Prod.fst he)) (congrArg Prod.snd he)

omit [NeZero q] in
theorem diff (e : ZMod q ≃ K) (hq : 1 < q) (d : ℕ) (a : K) :
    fieldHash a (code e (d+1) q) - fieldHash a (code e (d+1) 0) =
      a*(e 1-e 0) := by
  have hp : 0 < q := by omega
  simp only [fieldHash,code,Function.comp_apply,message,eval_finsetSum,eval_monomial,
    Nat.div_self hp,Nat.zero_div,Nat.cast_zero,ZMod.natCast_self]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [digits,Nat.div_eq_of_lt hq]
  ring

variable [Fintype V]

def hashes (rank : V ≃ Fin (Fintype.card V)) (e : ZMod q ≃ K) (d : ℕ) (a : K) (x : V) :=
  fieldHash a (code e d (rank x).val)

omit [DecidableEq V] [NeZero q] in
theorem unique (rank : V ≃ Fin (Fintype.card V)) (e : ZMod q ≃ K) (hq : 1 < q)
    (hn : q < Fintype.card V) (hd : 1 ≤ d) :
    Function.Injective (hashes rank e d) := by
  intro a b hab
  have hv (x : ℕ) (hx : x < Fintype.card V) :
      fieldHash a (code e d x) = fieldHash b (code e d x) := by
    simpa [hashes] using congrFun hab (rank.symm ⟨x,hx⟩)
  have : Fact (1 < q) := ⟨hq⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr (e.injective.ne one_ne_zero) : e 1 - e 0 ≠ 0)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [← diff e hq,← diff e hq,hv q hn,hv 0 (by omega)]

omit [DecidableEq V] [NeZero q] in
theorem fiber (rank : V ≃ Fin (Fintype.card V)) (e : ZMod q ≃ K)
    (a y : K) (d : ℕ) :
    count (fun x => hashes rank e d a x = y) ≤ (Fintype.card V-1)/q+1 := by
  let g (x : V) : Fin ((Fintype.card V-1)/q+1) :=
    ⟨(rank x).val/q,Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (rank x).isLt; omega))⟩
  rw [count_def,← Fintype.card_fin ((Fintype.card V-1)/q+1),← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  intro x hx z hz he
  have hm := congrArg Fin.val he
  change (rank x).val/q = (rank z).val/q at hm
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
  apply rank.injective
  apply Fin.ext
  apply second (d := d) e hm
  simp only [hashes,fieldHash,code,hm] at ht
  exact add_left_cancel ht

variable [Fintype K]

omit [DecidableEq V] in
theorem specification (rank : V ≃ Fin (Fintype.card V)) (e : ZMod q ≃ K)
    (hq : 1 < q) (hn : q < Fintype.card V) (hu : Fintype.card V ≤ q^(d+1)) :
    Function.Injective (hashes rank e d) ∧
    (∀ x y, x ≠ y → count (fun a => hashes rank e d a x = hashes rank e d a y) ≤ d) ∧
    (∀ a y, count (fun x => hashes rank e d a x = y) ≤ (Fintype.card V-1)/q+1) ∧
    Balanced (hashes rank e d) q := by
  have hd : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega] at hu
    simp at hu
    omega
  refine ⟨unique rank e hq hn hd,?_,fun a y => fiber rank e a y d,?_⟩
  · intro x y h
    apply (theorem52 K d).1
    exact fun he => h (rank.injective (Fin.ext (inject e
      ((rank x).isLt.trans_le hu) ((rank y).isLt.trans_le hu) he)))
  · intro a y
    apply (Nat.mul_le_mul_left _ (fiber rank e a y d)).trans
    rw [mul_add,mul_one]
    have ht := Nat.mul_div_le (Fintype.card V-1) q
    omega
end FieldDomain
end PolynomialVFT
