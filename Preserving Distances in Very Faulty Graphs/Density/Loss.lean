import Density.Specialize
namespace VeryFaulty.Unit.Density
open Finset

/-- A density loss uniform over the scale. This power test has no
rounding convention for a real root. -/
theorem loss {n p m a l : ℕ} (ha : 0 < a) (hl : 0 < l)
    (large : 8^(2*(a*l)) < n) (many : n^(l+1) ≤ p^l)
    (count : ∀ q : ℕ, p ≤ q*m → p ≤ (4*q)^a*n) :
    n*m^(2*(a*l)) < p^(2*(a*l)) := by
  have hn : 0 < n := lt_trans (by positivity) large
  have hp : 0 < p := by
    by_contra! h
    rw [show p = 0 by omega,zero_pow hl.ne'] at many
    exact (not_lt_of_ge many) (by positivity)
  by_cases hm : m = 0
  · rw [hm,zero_pow (by positivity : 2*(a*l) ≠ 0),mul_zero]
    exact pow_pos hp _
  let P := fun q : ℕ => p ≤ q*m
  have ex : ∃ q, P q := ⟨p,Nat.le_mul_of_pos_right _ (by omega)⟩
  let q := Nat.find ex
  have ok : p ≤ q*m := Nat.find_spec ex
  have pos : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega,zero_mul] at ok; omega
  have prev : (q-1)*m < p := Nat.lt_of_not_ge (Nat.find_min ex (show q-1 < q by omega))
  have upper : n ≤ (4*q)^(a*l) := by
    have e := many.trans (Nat.pow_le_pow_left (count q ok) l)
    rw [pow_succ',mul_pow,← pow_mul] at e
    exact Nat.le_of_mul_le_mul_right e (pow_pos hn _)
  have big : 8 < q-1 := by
    by_contra! e
    apply large.not_ge
    exact upper.trans (by rw [pow_mul 8]; exact Nat.pow_le_pow_left (by omega) _)
  have b : n < (q-1)^(2*(a*l)) := by
    rw [pow_mul]
    exact lt_of_le_of_lt upper (Nat.pow_lt_pow_left (by nlinarith [show q = q-1+1 by omega]) (Nat.mul_pos ha hl).ne')
  calc
    _ ≤ (q-1)^(2*(a*l))*m^(2*(a*l)) := Nat.mul_le_mul_right _ b.le
    _ = ((q-1)*m)^(2*(a*l)) := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left prev (by positivity)

variable {I J C U A : Type} {D M h : ℕ} [Fintype I] [Fintype U]
open Matching AB

theorem obstruction (f : A ↪ Box D M) (hh : 1 < h) (ρ : ℕ) (flat : ∀ a, norm (f a) = ρ)
    (s : I ↪ Box D M × Box D M) (t : J ↪ C × Grid D M h × Grid D M h)
    (R : I → J → Prop) (T : Finset J) (lab : I → J → U)
    (read : U → C × Grid D M h × Grid D M h)
    (realize : ∀ i j, j ∈ T → R i j → ∃ a : A × A,
      (t j).2 = move f (s i) a (Fin.last h) ∧
      read (lab i j) = ((t j).1,move f (s i) a (⟨1,by omega⟩ : Fin (h+1))))
    {n l B : ℕ} (dim : D ≤ B) (hl : 0 < l) (space : Fintype.card U ≤ n)
    (large : 8^(2*((2*B+4)*l)) < n) (many : n^(l+1) ≤ (Fintype.card I*T.card)^l) :
    n*(mass R T)^(2*((2*B+4)*l)) < (Fintype.card I*T.card)^(2*((2*B+4)*l)) := by
  apply loss (by omega) hl large many
  intro q dense
  apply (productBound f hh ρ flat s t R T lab read realize dense).trans
  apply Nat.mul_le_mul _ space
  by_cases hq : q = 0
  · simp [hq]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end VeryFaulty.Unit.Density
