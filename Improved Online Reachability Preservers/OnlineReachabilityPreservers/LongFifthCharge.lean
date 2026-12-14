import OnlineReachabilityPreservers.LongFifthCount
import OnlineReachabilityPreservers.SlenderCharge

/-! The return estimate survives vertex copies. Full exclusion through
h + 5 suffices to use the resulting pieces at that same cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings
open Slender (slots slots_mono)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

variable {V U : Type} {rows : Fin p → List V} {short : Fin p → List U}

variable [LinearOrder V] [Fintype V] {M R : ℕ}

theorem charge (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+5))
    (pos : 0 < h) (wide : 0 < W)
    (large : R * cost h * max (Fintype.card V) (slots rows W) ≤ M)
    (power : (R * cost h)^5 * ((Fintype.card V)^3*slots rows W*(eligible rows W).card^2) ≤ M^5) :
    R * (∑ i, (starts rows W h i).length) ≤ M := by
  obtain ⟨out,nd,ok,len,part⟩ := encode ss free W h
  have eq : eligible out W = eligible rows W := by
    ext i
    simp only [eligible,mem_filter,len]
  have same : slots out W = slots rows W := by simp only [slots,eq,len]
  refine (Nat.mul_le_mul_left R (sum_le_sum fun i _ => part i)).trans ?_
  rcases LongFifth.count nd ok pos wide with small|bound
  · rw [same] at small
    rw [mul_assoc] at large
    exact (Nat.mul_le_mul_left _ small).trans large
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [mul_pow] at power ⊢
  rw [mul_assoc] at power
  rw [eq,same] at bound
  exact (Nat.mul_le_mul_left _ bound).trans power

theorem split_loss (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (wide : 0 < W)
    (free : HalfBridgeFree (Before rows) (h+5))
    (dense : R * cost h * max (Fintype.card V) (slots rows W) ≤ M)
    (power : (R * cost h)^5 * ((Fintype.card V)^3*slots rows W*(eligible rows W).card^2) ≤ M^5) :
    ∃ pieces : ListBlockIndex rows W → List V,
      (∀ j, (pieces j).Sublist (splitListPaths rows W j)) ∧
      HalfBridgeFree (Before pieces) (h+4) ∧ Splice.Safe rows pieces Sigma.fst h ∧
      R*(∑ i, (rows i).length) ≤ R*(∑ j, (pieces j).length) + M := by
  obtain ⟨pieces,sub,ok,safe,paid⟩ := AllCrossings.split ss large (fun _ le => free (le.trans (by omega))) W
  have le := Nat.mul_le_mul_left R paid
  rw [mul_add] at le
  exact ⟨pieces,sub,ok,safe,le.trans (Nat.add_le_add le_rfl
    (LongFifth.charge ss free (by omega) wide dense power))⟩

end OnlineReachabilityPreservers.LongFifth
