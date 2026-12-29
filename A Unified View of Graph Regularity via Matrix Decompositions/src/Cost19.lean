import Size18

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn

-- q is any positive integral upper bound on 1/ε.
def factorBudget (K : ℝ) (a : ℕ) := 1 + ⌈18*(4*K+1)⌉₊ * a

theorem length_bound {q a s : ℕ} {K ε : ℝ}
    (hq : 0 < q) (he : 0 < ε) (hk : 0 ≤ K) (h : 1/ε ≤ q) (hs : s ≤ a*q^2) :
    length K ε s ≤ factorBudget K a * q^3 := by
  let c := ⌈18*(4*K+1)⌉₊
  have h1 : 18*(4*K+1)*s/ε ≤ (c:ℝ)*((a:ℝ)*q^2)*q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul (Nat.le_ceil _) (by exact_mod_cast hs) (by positivity)
      (by positivity)) h (by positivity) (by positivity)
  have h2 : ⌈18*(4*K+1)*s/ε⌉₊ ≤ c*a*q^3 := Nat.ceil_le.mpr (by
    push_cast
    exact h1.trans_eq (by ring))
  rw [length,factorBudget,add_mul,one_mul]
  exact Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne')) h2

def exponent (c q : ℕ) := 4 * (c*q^3) * (1 + Nat.clog 2 c + 3 * Nat.clog 2 q)

theorem exponential {r c q : ℕ} (h : r ≤ c*q^3) :
    (2*r*(2*r))^(2*r) ≤ 2^exponent c q := by
  let l := 1 + Nat.clog 2 c + 3 * Nat.clog 2 q
  have u : 2*r ≤ 2^l := by
    unfold l
    rw [pow_add,pow_add,pow_one,mul_comm 3 (Nat.clog 2 q),pow_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (h.trans
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) c)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) q) 3)))
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul u u) (2*r)).trans
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change _ ≤ 4*(c*q^3)*l
  exact le_trans (le_of_eq (show (l+l)*(2*r) = 4*r*l by ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

variable {V : Type} [Fintype V] [Nonempty V]
open GraphRegularity.Dynamic

theorem joins {q a s : ℕ} {K ε : ℝ}
    (hq : 0 < q) (he : 0 < ε) (hk : 0 ≤ K) (h : 1/ε ≤ q) (hs : s ≤ a*q^2)
    (d : V → ℝ) (C : Fin (length K ε s) → Cut V) (u v : Dynamic.Tree V) :
    let r := length K ε s
    let F := fun t => candidates (resolution r (height (tree V))) t d C
    (F u).card * (F v).card ≤
      2^(4 * exponent (factorBudget K a) q) + (2 * (Fintype.card V+1)^2)^4 := by
  intro r F
  let E := exponent (factorBudget K a) q
  let N := 2 * (Fintype.card V + 1)^2
  have b (t) : (F t).card ≤ 2^E * N := by
    apply (bounded_states (by unfold length; omega) d C t).trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (exponential (length_bound hq he hk h hs))))
    unfold E N
    exact le_of_eq (by ring)
  apply (Nat.mul_le_mul (b u) (b v)).trans
  change _ ≤ 2^(4*E) + N^4
  rw [mul_comm 4 E,pow_mul]
  have core (x y : ℕ) : x*y*(x*y) ≤ x^4+y^4 := by
    rcases le_total x y with h|h
    · have q := Nat.mul_le_mul_right y h
      exact (Nat.mul_le_mul q q).trans (le_trans (le_of_eq (show y*y*(y*y) = y^4 by ring)) (Nat.le_add_left _ _))
    · have q := Nat.mul_le_mul_left x h
      exact (Nat.mul_le_mul q q).trans (le_trans (le_of_eq (show x*x*(x*x) = x^4 by ring)) (Nat.le_add_right _ _))
  exact core _ _

end GraphRegularity.Learn
