import OnlineReachabilityPreservers.ZFixedActive
import OnlineReachabilityPreservers.ZFixedPacking
import OnlineReachabilityPreservers.OrderedTransfer

/-! Keep all cuts fixed on an input subfamily. Only marks must be
spread, and only long crossings without a short substitute are tested. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k d C r b : ℕ} {rows : Family n p}

def Test (rows : Family n p) (r k b C d : ℕ) : Prop :=
  ∃ core : Family n p, (∀ i, (core i).Sublist (rows i)) ∧ HalfCrossing.Unique core ∧
    ∃ S : Fin p → Finset (Fin n), (∀ i, S i ⊆ (core i).toFinset) ∧
      mass rows ≤ C * ∑ i, (S i).card ∧ Spread S (mass rows) d ∧
      Packing core (mass rows/p) r k b S

def denom (r k b C d : ℕ) := max 1 (max (C * price r * 4096 * (1152*523))
  (charge d (8*(C * price r * (4*width k b))^2)))

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (budget : 2*r+6 ≤ k) (pos : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (pm : 0 < mass rows) (test : Test rows r k b C d) :
    Clean n p k (mass rows) (denom r k b C d) := by
  let M := mass rows
  by_cases long : p ≤ M
  case neg =>
    exact OrderedExpansion.from_full
      (Cascade.linear (k := k) (C := 1) hn hp pm (by decide)
        (by change M ≤ 1 * max n p; omega)) le_rfl (le_max_left ..)
  obtain ⟨core,part,one,S,incl,share,spread,pack⟩ := test
  have nd (i) := (part i).nodup (ss i)
  have legal : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (half := true) (k := k) ss part free
  have cap : mass core ≤ M := sum_le_sum fun i _ => (part i).length_le
  let W := M/p
  have pw : 0 < W := Nat.div_pos long hp
  have bound := blockIndex_card_precise (fun i => (core i).toFinset) pw
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (nd _)] at bound
  change Fintype.card (ListBlockIndex core W) ≤ p + mass core / W at bound
  have slots : Fintype.card (ListBlockIndex core W) ≤ 3*p := by
    have twice : mass core/W ≤ 2*p := by
      apply Nat.le_of_mul_le_mul_right _ pw
      have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
      have b := Nat.le_mul_of_pos_right p pw
      rw [mul_add,mul_one] at a
      rw [mul_assoc]
      exact (Nat.div_mul_le_self _ _).trans (by omega)
    omega
  rcases choice nd legal budget pos hn hp slots incl cap pm share with low|⟨T,sub,ts,quiet⟩
  · exact OrderedExpansion.from_full low le_rfl ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨A,inside,pay,fixed⟩ := isolate pack sub ts quiet
  obtain ⟨v,hv,q,hq,out,s,l,lo,hi,caps⟩ :=
    active nd legal one hp long cap incl spread (fun i => (inside i).trans (sub i)) pay fixed
  exact ⟨v,hv,q,hq,out,s,l,lo.trans (Nat.mul_le_mul_right _
    ((le_max_right ..).trans (le_max_right ..))),hi,caps⟩

end OnlineReachabilityPreservers.FixedReturn
