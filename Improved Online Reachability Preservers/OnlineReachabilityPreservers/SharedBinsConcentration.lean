import OnlineReachabilityPreservers.SharedBinsCleaning

/-! A directly checkable special case. On each side take a set
carrying eight ninths of the mass. Its maximum need only be at most
twice its own mean, with no condition on how the two sets meet. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SharedBins
open Finset
variable {n p k M : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}

def Spread {V I : Type*} (X : I → Finset V) (S : Finset I) (M : ℕ) : Prop :=
  let A := ∑ i ∈ S, (X i).card
  8*M ≤ 9*A ∧ ∀ i ∈ S, S.card * (X i).card ≤ 2*A

theorem capacity {b : ℕ} (hn : 0 < n) (hb : 0 < b) (le : b ≤ n) (high : 8*n ≤ M) :
    16*M ≤ 9*b*(n/b*(4*M/n)) := by
  have fit : n ≤ 2*b*(n/b) := by
    have lt := Nat.lt_mul_div_succ n hb
    have pos := Nat.le_mul_of_pos_right b (Nat.div_pos le hb)
    rw [mul_add,mul_one] at lt
    rw [mul_assoc]
    omega
  have mass : 32*M ≤ 9*n*(4*M/n) := by
    have lt := Nat.lt_mul_div_succ (4*M) hn
    rw [mul_add,mul_one] at lt
    rw [mul_assoc]
    omega
  have h := Nat.mul_le_mul_right (4*M/n) fit
  nlinarith only [mass,h]

theorem credit {V : Type*} {X : Fin n → Finset V} {S : Finset (Fin n)}
    (hn : 0 < n) (high : 8*n ≤ M) (spread : Spread X S M) :
    0 < n/S.card ∧ 8*M ≤ 9*score X S (n/S.card*(4*M/n)) := by
  let A := ∑ i ∈ S, (X i).card
  let B := n/S.card*(4*M/n)
  obtain ⟨enough,bounded⟩ := spread
  have pos : 0 < A := by unfold A; omega
  have non : 0 < S.card := by
    by_contra! small
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
    simp [A,emp] at pos
  have le : S.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have cap : 16*M ≤ 9*S.card*B := capacity hn non le high
  refine ⟨Nat.div_pos le non,Nat.le_of_mul_le_mul_right ?_ pos⟩
  change 8*M*A ≤ 9*score X S B*A
  rw [mul_right_comm 9,score]
  unfold A
  rw [mul_sum,mul_sum S _ (9*_)]
  refine sum_le_sum fun i m => ?_
  change _ ≤ 9*A*min B (X i).card
  rcases le_total (X i).card B with lo|hi
  · rw [min_eq_right lo]
    exact Nat.mul_le_mul_right _ enough
  rw [min_eq_left hi]
  apply Nat.le_of_mul_le_mul_left _ non
  calc
    _ = 8*M*(S.card*(X i).card) := by ring
    _ ≤ 8*M*(2*A) := Nat.mul_le_mul_left _ (bounded i m)
    _ = 16*M*A := by ring
    _ ≤ 9*S.card*B*A := Nat.mul_le_mul_right _ cap
    _ = _ := by ring

theorem fits_of_spread (hn : 0 < n) (hp : 0 < p)
    {V : Finset (Fin n)} {I : Finset (Fin p)}
    (degrees : Spread (hits rows) V (mass rows))
    (lengths : Spread (marks rows) I (mass rows))
    (high : 8*max n p < mass rows) : Fits rows := by
  obtain ⟨pr,a⟩ := credit hn (by omega) degrees
  obtain ⟨pq,b⟩ := credit hp (by omega) lengths
  exact ⟨V,I,_,_,pr,pq,Nat.mul_div_le ..,Nat.mul_div_le ..,by omega⟩

theorem concentrated (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    {V : Finset (Fin n)} {I : Finset (Fin p)}
    (degrees : Spread (hits rows) V (mass rows))
    (lengths : Spread (marks rows) I (mass rows)) : Result half n p k (mass rows) :=
  indexed ss legal two hn hp dense long (fits_of_spread hn hp degrees lengths)

theorem literal_concentrated (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (legal : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    {V : Finset (Fin n)} {I : Finset (Fin p)}
    (degrees : Spread (hits rows) V (mass rows))
    (lengths : Spread (marks rows) I (mass rows)) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
      mass rows ≤ 10*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  literal distinct ne ss legal two hn hp dense (fits_of_spread hn hp degrees lengths)

end OnlineReachabilityPreservers.SharedBins
