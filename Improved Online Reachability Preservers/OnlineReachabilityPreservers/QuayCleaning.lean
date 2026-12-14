import OnlineReachabilityPreservers.QuayJoint

/-! A test on lengths alone after taking any linear, triangle-free
restriction. All averages continue to refer to the original input. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open River Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W d : ℕ} {rows : Fin p → List (Fin n)}

def Test (rows : Fin p → List (Fin n)) (M : ℕ) :=
  771*M + 68*cost rows (4*M/p) ≤ 1000*∑ i, (rows i).length

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)} (sub : ∀ i, (thin i).Sublist (rows i))
    (meet : LinearMeet thin) (safe : NoDirectedComparisonTriangle thin)
    (test : Test thin (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  by_contra bad
  exact (joint (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) bad).not_ge test

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)} (sub : ∀ i, (thin i).Sublist (rows i))
    (meet : LinearMeet thin) (safe : NoDirectedComparisonTriangle thin)
    (test : Test thin (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long =>
      indexed ss free hn hp dense long sub meet safe test)

theorem row (room : d = 0 ∨ W ≤ 3*d) : bill d W * W ≤ 3*d := by
  by_cases empty : d = 0
  · simp [empty,bill,blocks]
  have fit := room.resolve_left empty
  rw [bill,blocks,ite_eq_right empty]
  by_cases zero : (d-1)/W = 0
  · simpa [zero] using fit
  have eq : ((d-1)/W+1-2) + ((d-1)/W+1-1) + ((d-1)/W+1) = 3*((d-1)/W) := by omega
  rw [eq,mul_assoc]
  exact Nat.mul_le_mul_left 3 ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))

theorem wide (mass : 771*M ≤ 796*∑ i, (rows i).length)
    (room : ∀ i, (rows i).length = 0 ∨ 4*M/p ≤ 3*(rows i).length) :
    Test rows M := by
  have fit : cost rows (4*M/p) ≤ 3*∑ i, (rows i).length := by
    rw [cost,sum_mul,mul_sum]
    exact sum_le_sum fun i _ => row (room i)
  unfold Test
  omega

end OnlineReachabilityPreservers.Quay
