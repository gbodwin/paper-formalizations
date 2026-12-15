import OnlineReachabilityPreservers.ZoneJuniperCap

/-! Starting-average bounds for the full benchmark at any cutoff from two on. Either of two upper tails suffices. The original vertex and path counts are the two budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

variable {input : Fin p → List (Fin n)}

theorem indexed (ss : ∀ i, (input i).Nodup) (two : 2 ≤ k)
    (free : BridgeFree (Before input) k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (input i).length) (long : p ≤ ∑ i, (input i).length)
    (tail : Tail (fun i => (input i).length) (∑ i, (input i).length)) :
    Result n p k (∑ i, (input i).length) := by
  let M := ∑ i, (input i).length
  by_cases small : M ≤ 8*max n p
  · exact regularization_list_frozen_low_mass input ss free.halfFree two hn hp dense long small
  obtain ⟨A,h,share⟩ := trim input ss free hn hp (M:=M) rfl (by omega) (by omega)
  apply h.done share
  · exact sum_congr rfl fun i _ => splitListVertices_length input _ i
  · have same : (fun i => (splitListVertices input (4*M/n) i).length) =
        (fun i => (input i).length) := funext (splitListVertices_length input _)
    rw [same]
    exact tail

theorem distinct (inj : Function.Injective input) (ne : ∀ i, input i ≠ [])
    (ss : ∀ i, (input i).Nodup) (two : 2 ≤ k) (free : BridgeFree (Before input) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (input i).length)
    (tail : Tail (fun i => (input i).length) (∑ i, (input i).length)) :
    let M := ∑ i, (input i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧
      BridgeFree (Before out) k ∧ M ≤ 8*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=8)
    input inj ne ss free two hn hp dense le_rfl (fun long =>
      indexed ss two free hn hp dense long tail)

theorem bounded {d : Fin p → ℕ} (cap : ∀ i, p*d i ≤ 100*(∑ j, d j)) :
    Tail d (∑ j, d j) := by
  left
  unfold capped
  simp_rw [min_eq_right (cap _)]
  rw [← mul_sum]
  omega

theorem of_ten {d : Fin p → ℕ} (tail : TenMean.ThinTail d M) : Tail d M := by
  right
  have increase : capped d (10*M) ≤ capped d (50*M) :=
    sum_le_sum fun _ _ => min_le_min_right _ (by omega)
  change 39*(p*M) ≤ 40*capped d (10*M) at tail
  omega

end OnlineReachabilityPreservers.HundredMean
