import VeryFaulty.OracleFamily
namespace VeryFaulty.Unit
open Finset

/-- Every pair from one row meeting the two endpoints of a demand
has to belong to its own row. -/
structure Matching (C R U : Type) where
  left : C → R → U
  right : C → R → U
  induced : ∀ c r d u v, left c r = left d u → right c r = right d v →
    d = c ∧ u = r ∧ v = r

namespace Matching
abbrev Box (D m : ℕ) := Fin D → Fin m
variable {D m : ℕ}
def norm (x : Box D m) := ∑ i, (x i).val ^ 2

theorem strict {a b c : Box D m}
    (mid : ∀ i, 2*(a i).val = (b i).val + (c i).val)
    (hb : norm b = norm a) (hc : norm c = norm a) : b = a := by
  by_contra h
  have bad : 2 * norm a < norm b + norm c := by
    unfold norm; rw [two_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      nlinarith [mid i,sq_nonneg ((b i).val - (a i).val : ℤ),
        congrArg (fun z : ℕ => z^2) (mid i)]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine ⟨i,mem_univ _,?_⟩
    have ne : (b i).val ≠ (a i).val := fun e => hi (Fin.ext e)
    have p := mid i
    have q := congrArg (fun z : ℕ => z^2) p
    rcases lt_or_gt_of_ne ne with l|l <;> nlinarith
  omega

def fromSphere {R : Type} (f : R ↪ Box D m) (eq : ∀ r s, norm (f r) = norm (f s)) :
    Matching (Box D m) R (Box D (2*m)) where
  left c r i := ⟨(c i).val + (f r i).val,by omega⟩
  right c r i := ⟨(c i).val + (m - 1 - (f r i).val),by omega⟩
  induced c r d u v h k := by
    have p i := congrArg Fin.val (congrFun h i)
    have q i := congrArg Fin.val (congrFun k i)
    simp only at p q
    have mid (i) : 2*(f r i).val = (f u i).val + (f v i).val := by
      have := p i; have := q i; omega
    obtain rfl := f.injective (strict mid (eq u r) (eq v r))
    refine ⟨?_,rfl,f.injective ?_⟩
    · funext i; apply Fin.ext; have := p i; omega
    · funext i; apply Fin.ext; have := mid i; omega

theorem build (R : Type) [Fintype R]
    (size : (D*m^2+1)*Fintype.card R < m^D) :
    Nonempty (Matching (Box D m) R (Box D (2*m))) := by
  classical
  let f : Box D m → Fin (D*m^2+1) := fun x => ⟨norm x,by
    apply Nat.lt_succ_of_le
    exact (sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left (x i).isLt.le 2)).trans
      (by simp)⟩
  have hh : Fintype.card (Fin (D*m^2+1)) * Fintype.card R < Fintype.card (Box D m) := by
    simpa only [Box,Fintype.card_fun,Fintype.card_fin] using size
  by_contra no
  have small (z) : Fintype.card {x // f x = z} ≤ Fintype.card R := by
    by_contra! big
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le big.le
    apply no
    exact ⟨fromSphere (e.trans (Function.Embedding.subtype _)) (by
      intro r s
      exact congrArg Fin.val ((e r).property.trans (e s).property.symm))⟩
  apply hh.not_ge
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact (sum_le_sum (s := univ) (fun i _ => small i)).trans (by simp)
end Matching
end VeryFaulty.Unit
