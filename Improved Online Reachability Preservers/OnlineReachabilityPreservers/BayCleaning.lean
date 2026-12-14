import OnlineReachabilityPreservers.BayClasses

/-! The original-average test allows unrestricted short-row interactions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
open Quay
variable {M : ℕ}

theorem joint (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows (4*M/p))
    (safe : WideSafe rows (4*M/p)) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    1000*(∑ i, (rows i).length) < 771*M + 68*cost rows (4*M/p) := by
  let W := 4*M/p
  let b (i : Fin p) := blocks (rows i).length W
  have total : cost rows W = (∑ i, (b i - 1 - 1))*W +
      (∑ i, (b i - 1))*W + (∑ i, (b i - 0))*W := by
    unfold cost
    simp only [bill,b,Nat.sub_sub,sum_add_distrib,add_mul,Nat.sub_zero]
  by_cases small : 2*cost rows W ≤ 7*M
  · obtain ⟨A,subA,okA,sizeA,mid⟩ := Bay.middle ss meet safe free
    obtain ⟨K,eq,B,subB,okB,sizeB,cross⟩ := Bay.partition ss meet safe free
    obtain ⟨C,subC,off,ec⟩ := River.complement rows ss W
    rw [total] at small
    have a := charge ss subA okA hn hp dense long upper fail (fun _ => 1)
      (fun i => b i - 1) mid (by change 2*((∑ i, (b i - 1 - 1))*W) ≤ _;omega)
    have c := charge ss subC (plain ss meet safe free off)
      hn hp dense long upper fail (fun _ => 0) b
      (fun i x h => ⟨Nat.zero_le _,place (List.mem_toFinset.mp (subC i h))⟩)
      (by change 2*((∑ i, (b i - 0))*W) ≤ _;omega)
    have d := charge ss subB okB hn hp dense long upper fail (fun _ => 1) b
      (fun i x h => ⟨first (cross i x h),place (List.mem_toFinset.mp (subB i h))⟩)
      (by change 2*((∑ i, (b i - 1))*W) ≤ _;omega)
    rw [sizeA] at a
    rw [sizeB] at d
    rw [ec,eq,total]
    exact lt_of_eq_of_lt (by ring) ((add_lt_add (add_lt_add a d) c).trans_eq (by ring))
  · change _ < _ + 68*cost rows W
    omega

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)} (sub : ∀ i, (thin i).Sublist (rows i))
    (meet : WideMeet thin (4*(∑ i, (rows i).length)/p)) (safe : WideSafe thin (4*(∑ i, (rows i).length)/p))
    (test : Quay.Test thin (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  let M := ∑ i, (rows i).length
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  by_contra bad
  exact (Bay.joint (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) bad).not_ge test

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)} (sub : ∀ i, (thin i).Sublist (rows i))
    (meet : WideMeet thin (4*(∑ i, (rows i).length)/p)) (safe : WideSafe thin (4*(∑ i, (rows i).length)/p))
    (test : Quay.Test thin (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long =>
      Bay.indexed ss free hn hp dense long sub meet safe test)

end OnlineReachabilityPreservers.Bay
