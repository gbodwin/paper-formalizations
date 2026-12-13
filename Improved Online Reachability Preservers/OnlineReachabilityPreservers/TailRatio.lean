import OnlineReachabilityPreservers.TailOutput

/-! Count paths when paths are fewer, and vertices when vertices are fewer.
This choice gives an unconditional loss for every positive input mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tail
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M : ℕ}

def factor (n p M : ℕ) := Nat.sqrt (n^2*p^2*min n p / M^4) + 1

theorem factor_fits (n p : ℕ) (pos : 0 < M) : Fits n p M (factor n p M) := by
  have lt : n^2*p^2*min n p / M^4 < (factor n p M)^2 := by
    rw [pow_two (factor n p M)]
    exact Nat.lt_succ_sqrt (n^2*p^2*min n p / M^4)
  have base := ((Nat.div_lt_iff_lt_mul (by positivity : 0 < M^4)).mp lt).le
  rcases le_total n p with le|le
  · right
    rw [min_eq_left le,show n^2*p^2*n=n^3*p^2 by ring] at base
    exact base
  left
  rw [min_eq_right le,show n^2*p^2*p=n^2*p^3 by ring] at base
  exact base.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

theorem indexed (rows : Family n p) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (low : 2 ≤ h) (high : h ≤ 4)
    (positive : 0 < mass rows) :
    Clean n p (h+4) (mass rows) (cost h (factor n p (mass rows))) :=
  output rows ss free low high positive (Nat.succ_pos _) (factor_fits n p positive)

theorem literal (rows : Family n p) (distinct : Function.Injective rows)
    (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (low : 2 ≤ h) (high : h ≤ 4)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) :
    let M := mass rows
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q,
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      HalfBridgeFree (Before out) (h+4) ∧
      M ≤ (18*cost h (factor n p M))*mass out ∧ mass out ≤ M ∧ listOutputAverageCaps out :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half:=true) (k:=h+4)
    rows distinct ne ss free (by omega) hn hp dense
    (fun _ => indexed rows ss free low high (hn.trans_le dense))

end OnlineReachabilityPreservers.Tail
