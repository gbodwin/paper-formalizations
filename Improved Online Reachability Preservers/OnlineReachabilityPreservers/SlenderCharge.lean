import OnlineReachabilityPreservers.SlenderCount
import OnlineReachabilityPreservers.SpliceFull

/-! The deletion budget is valid on any ordered vertex type. Both
support counts decrease under shortening, even with new vertex labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

variable {V U : Type} {rows : Fin p → List V} {short : Fin p → List U}

theorem slots_mono (le : ∀ i, (short i).length ≤ (rows i).length) (W : ℕ) :
    slots short W ≤ slots rows W := by
  apply (sum_le_sum (s := eligible short W) (fun i _ => (show (short i).length/W ≤ (rows i).length/W from Nat.div_le_div_right (le i)))).trans
  apply sum_le_sum_of_subset
  exact fun i m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans_le (le i)⟩

theorem slots_le (rows : Fin p → List V) (W : ℕ) :
    slots rows W ≤ (∑ i, (rows i).length) / W := by
  by_cases pos : 0 < W
  · rw [Nat.le_div_iff_mul_le pos,slots,sum_mul]
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (rows i |>.length) W)).trans
      (sum_le_sum_of_subset (subset_univ _))
  simp [slots,show W = 0 by omega]

variable [LinearOrder V] [Fintype V] {M R : ℕ}

theorem charge (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (pos : 0 < h)
    (large : R * cost h * max (Fintype.card V) (eligible rows W).card ≤ M)
    (power : (R * cost h)^4 * ((Fintype.card V)^2*slots rows W*(eligible rows W).card^2) ≤ M^4) :
    R * (∑ i, (starts rows W h i).length) ≤ M := by
  obtain ⟨out,nd,ok,len,part⟩ := encode ss free W h
  have eq : eligible out W = eligible rows W := by
    ext i
    simp only [eligible,mem_filter,len]
  have same : slots out W = slots rows W := by simp only [slots,eq,len]
  refine (Nat.mul_le_mul_left R (sum_le_sum fun i _ => part i)).trans ?_
  rcases Slender.count nd ok pos W with small|bound
  · rw [eq] at small
    rw [mul_assoc] at large
    exact (Nat.mul_le_mul_left _ small).trans large
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [mul_pow] at power ⊢
  rw [mul_assoc] at power
  rw [eq,same] at bound
  exact (Nat.mul_le_mul_left _ bound).trans power

theorem split_loss (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (dense : R * cost h * max (Fintype.card V) (eligible rows W).card ≤ M)
    (power : (R * cost h)^4 * ((Fintype.card V)^2*slots rows W*(eligible rows W).card^2) ≤ M^4) :
    ∃ pieces : ListBlockIndex rows W → List V,
      (∀ j, (pieces j).Sublist (splitListPaths rows W j)) ∧
      HalfBridgeFree (Before pieces) (h+4) ∧ Splice.Safe rows pieces Sigma.fst h ∧
      R*(∑ i, (rows i).length) ≤ R*(∑ j, (pieces j).length) + M := by
  obtain ⟨pieces,sub,ok,safe,paid⟩ := AllCrossings.split ss large free W
  have le := Nat.mul_le_mul_left R paid
  rw [mul_add] at le
  exact ⟨pieces,sub,ok,safe,le.trans (Nat.add_le_add le_rfl
    (Slender.charge ss free (by omega) dense power))⟩

end OnlineReachabilityPreservers.Slender
