import OnlineReachabilityPreservers.RiverRemainder
import OnlineReachabilityPreservers.RiverCredit
import OnlineReachabilityPreservers.LocalFrozenLowMass

/-! A sufficient test at the starting averages for full cutoff eight.
The reference mass belongs to the original input, before any deletions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {rows : Fin p → List (Fin n)}

def Test (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  97*M ≤ 100*tally rows W ∨
    ∃ U : Fin n → Finset (Fin p), (∀ x, U x ⊆ column rows W x) ∧
      (∀ x, Enough rows W x (U x)) ∧ 97*M ≤ 300*∑ x, (U x).card

theorem frozen (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (test : Test rows M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧ M ≤ 512*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  obtain ⟨T,sub,cross,avoid,third,best⟩ := columns rows W
  have share : 97*M ≤ 300*∑ i, (T i).card := by
    change 97*M ≤ 100*tally rows W ∨ _ at test
    rcases test with all | ⟨U,inside,ok,paid⟩
    · omega
    exact paid.trans (Nat.mul_le_mul_left _ (best U inside ok))
  obtain ⟨A,fit,pieces,nd,legal,width,mass⟩ :=
    remainder ss meet safe free sub cross avoid pos upper
  have cap : (∑ j, (pieces j).length) ≤ M := by
    rw [mass]
    apply le_trans _ upper
    exact sum_le_sum fun i _ => (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))
  exact clean pieces nd legal hn hp dense long (by simpa only [Fintype.card_coe] using fit)
    width cap (by rw [mass];exact share)

def Witness (src : Fin p → List (Fin n)) : Prop :=
  ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Sublist (src i)) ∧
    LinearMeet rows ∧ NoDirectedComparisonTriangle rows ∧ Test rows (∑ i, (src i).length)

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (w : Witness rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧ M ≤ 512*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  intro M
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  obtain ⟨thin,sub,meet,safe,test⟩ := w
  exact frozen (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) test

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (w : Witness rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512)
    rows inj ne ss free (by decide) hn hp dense (by decide) (fun long => indexed ss free hn hp dense long w)

end OnlineReachabilityPreservers.River
