import ReachabilityPreservers.ShortOracle
namespace ReachabilityPreservers.Short
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem dot_width {B w : ℕ} (a : I → ℤ) (p : I → ℕ)
    (h : ∀ i, (a i).natAbs ≤ B) (u : ∀ i, p i ≤ 2^w) (s : Finset I) :
    (∑ i ∈ s, a i * p i).natAbs ≤ 2^(Fintype.card I+B+w) := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, B * 2^w := sum_le_sum fun i _ => by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (h i) (u i)
    _ = s.card * B * 2^w := by simp [mul_assoc]
    _ ≤ _ := by
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        ((card_le_univ _).trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le)

namespace LP
variable [DecidableEq J] {L : LP I J} {B : ℕ}

theorem encoding (f : L.fits B) (a : Fintype.card I ≤ B) (b : Fintype.card J ≤ B) :
    let n := Fintype.card I
    let m := Fintype.card J
    let D := Fintype.card (Col I J)
    let R := Fintype.card (Eqn I J)
    (∀ j i, (L.system j i).natAbs < 2^bits B) ∧
    D ≤ 4*B+2 ∧ R ≤ 2*B+2 ∧
    D*R ≤ (4*B+2)*(2*B+2) ∧
    inputBits n m B ≤ (B*B+B+B)*(B+2) ∧
    outputBits n m B ≤ (B+B+(B+B)+1+1)*(poly B+1) := by
  have d : Fintype.card (Col I J) ≤ 4*B+2 := by
    simp only [Col,Fintype.card_option,Fintype.card_sum]
    omega
  have r : Fintype.card (Eqn I J) ≤ 2*B+2 := by
    simp only [Eqn,Fintype.card_option,Fintype.card_sum]
    omega
  exact ⟨fun j i => (coefficients f j i).trans_lt (Nat.lt_pow_succ_log_self (by decide) _),
    d,r,Nat.mul_le_mul d r,(lengths a b).2⟩

theorem partial_sums (f : L.fits B) (a : Fintype.card I ≤ B) (b : Fintype.card J ≤ B)
    {p : Code I J} (k : ∀ i, p i ≤ 2^budget (Fintype.card I) (Fintype.card J) B)
    (j : Eqn I J) (s : Finset (Col I J)) :
    (∑ i ∈ s, L.system j i * p i).natAbs ≤ 2^(5*B+2+poly B) := by
  have := (encoding f a b).2.1
  have := (lengths a b).1
  apply (dot_width _ _ (coefficients f j) k s).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)
end LP
end ReachabilityPreservers.Short

namespace ReachabilityPreservers.MDGC.Sparse
variable {V : Type*} [LinearOrder V] [Fintype V]

def graphBound (n h : ℕ) :=
  let N := 2*(3*(n+1))^h+1
  N*n^2 + (3*(2*N+n^2*(4*N+2))+(n^2+1))

theorem graph_size (G Q : Graph V) (r : V) (h : ℕ) :
    ceiling (pattern G r h) Q ≤ graphBound (Fintype.card V) h := by
  have a := (pattern_spec G r h).2.2
  have b : Q.card ≤ Fintype.card V ^ 2 := by simpa [sq] using Finset.card_le_univ Q
  exact Nat.add_le_add (Nat.mul_le_mul_right _ a)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ a)
      (Nat.mul_le_mul b (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _))))
      (Nat.add_le_add_right b _))
end ReachabilityPreservers.MDGC.Sparse
