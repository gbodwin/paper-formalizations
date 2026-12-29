import Generate.Horner
import Mathlib.FieldTheory.Finite.GaloisField

namespace PolynomialVFT.Generate.Field
open Finset FieldDomain Module

def value {r : ℕ} (p : ℕ) (T : Tensor r) (d i x : ℕ) :=
  compute p (p^r) T (packet p r i) d x

noncomputable section
attribute [local instance] Classical.propDecidable
variable {p r d : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable {V : Type} [Fintype V]

def points (b : Basis (Fin r) (ZMod p) K) := (serial (p^r)).symm.trans (labels b)

theorem point_eval (b : Basis (Fin r) (ZMod p) K) (i : Fin (p^r)) (d x : ℕ) :
    value p (coeff b) d i.val x =
      reprV b (fieldHash (points b i) (code (labels b) d x)) := by
  have hh := packet_spec b i.val
  rw [Nat.mod_eq_of_lt i.isLt] at hh
  unfold value
  rw [hh,compute_spec]
  rfl

def Exact (rank : V ≃ Fin (Fintype.card V)) (p : ℕ) (T : Tensor r) (d : ℕ) :=
  let H := fun i : Fin (p^r) => fun x : V => value p T d i.val (rank x).val
  (∀ i j k : Fin r, T[i.val][j.val][k.val] < p) ∧
  (∀ i x (k : Fin r), (H i x)[k.val] < p) ∧
  Function.Injective H ∧
  (∀ x y, x ≠ y → count (fun i => H i x = H i y) ≤ d) ∧
  (∀ i y, count (fun x => H i x = y) ≤ (Fintype.card V-1)/(p^r)+1)

theorem basis_exact [Fintype K] (b : Basis (Fin r) (ZMod p) K)
    (rank : V ≃ Fin (Fintype.card V)) (hq : 1 < p^r)
    (hn : p^r < Fintype.card V) (hu : Fintype.card V ≤ (p^r)^(d+1)) :
    Exact rank p (coeff b) d := by
  unfold Exact
  intro H
  let h := hashes rank (labels b) d
  have eq (i : Fin (p^r)) (x : V) : H i x = reprV b (h (points b i) x) :=
    point_eval b i d (rank x).val
  obtain ⟨hi,hc,hb,_⟩ := specification rank (labels b) hq hn hu
  refine ⟨bounded b,?_,?_,?_,?_⟩
  · intro i x k
    rw [eq]
    simp only [reprV,Vector.getElem_ofFn]
    exact ZMod.val_lt _
  · intro i j he
    apply (points b).injective
    apply hi
    funext x
    apply repr_inj b
    change reprV b (h (points b i) x) = reprV b (h (points b j) x)
    rw [← eq,← eq,he]
  · intro x y he
    apply le_trans _ (hc x y he)
    rw [count_def,count_def,← card_image_of_injective _ (points b).injective]
    apply card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hg := (mem_filter.mp hi).2
    rw [eq,eq] at hg
    exact mem_filter.mpr ⟨mem_univ _,repr_inj b hg⟩
  · intro i y
    by_cases hy : ∃ z, reprV b z = y
    · obtain ⟨z,rfl⟩ := hy
      exact (count_mono fun x he => repr_inj b ((eq i x).symm.trans he)).trans (hb (points b i) z)
    · have hh (x : V) : H i x ≠ y := fun he => hy ⟨_,(eq i x).symm.trans he⟩
      simp [count,hh]

/-- No field or arithmetic existence hypothesis. This includes the binary
chunk sizes on p. 16. The coefficient tensor is existential. -/
theorem prime_power (rank : V ≃ Fin (Fintype.card V)) (hr : 0 < r)
    (hn : p^r < Fintype.card V) :
    ∃ T : Tensor r, Exact rank p T (Nat.clog (p^r) (Fintype.card V) - 1) := by
  have hq : 1 < p^r := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt hr.ne'
  have hs := Nat.clog_pos hq (hq.trans hn)
  let K := GaloisField p r
  let : Fintype K := Fintype.ofFinite K
  let b : Basis (Fin r) (ZMod p) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p hr.ne')
  refine ⟨_,basis_exact b rank hq hn ?_⟩
  rw [Nat.sub_add_cancel hs]
  exact Nat.le_pow_clog hq _

end
end PolynomialVFT.Generate.Field
