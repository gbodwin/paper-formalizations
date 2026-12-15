import OnlineReachabilityPreservers.ZoneFrostCopies
import OnlineReachabilityPreservers.ZoneFrostWitness
import OnlineReachabilityPreservers.SortedTerminal

/-! Reduction at the original half cutoff, with no relation required between the two budgets. Use the average degree after the first two restrictions to bound the height. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Detour RowBand Comparison Finset
open TerminalSequence (depth)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T R M : ℕ} {rows : Family n p}
open TerminalCut
open TerminalSequence (tested)
open SortedTerminal (pruning)
def start (a g : ℕ) := 4*TerminalSequence.fee a*pruning g
def scaleCost (a g T : ℕ) := start a g * cost (depth a) T
def heightRatio (a g n p M : ℕ) := p / max 1 (M / start a g / n)

theorem reduce (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (a+g+4))
    (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (hq : 0 < depth a) (hn : 0 < n)
    (ht : 0 < T) (size : heightRatio a g n p (mass rows) < 2^(T^(2^depth a))) :
    mass rows ≤ start a g * n ∨
      ∃ S, mass rows ≤ scaleCost a g T * S ∧ S ≤ mass rows ∧
        Ember.One n p (a+g+4) S (2*charge (depth a)) := by
  obtain ⟨mid,sub₀,paid₀,cut₀⟩ := TerminalSequence.reserve a ss
  have ok : HalfBridgeFree (Before mid) (a+g+4) := localOrderAdmissible_of_sublist
    (half:=true) ss sub₀ free
  obtain ⟨part,sub,paid,safe⟩ := eliminate_half_cycles mid (fun i => (sub₀ i).nodup (ss i))
    pg (fun _ le => ok (le.trans fit))
  have inside i := (sub i).trans (sub₀ i)
  have fund : mass rows ≤ start a g * mass part := by
    rw [start,mul_assoc (4*TerminalSequence.fee a)]
    exact paid₀.trans (Nat.mul_le_mul_left _ paid)
  by_cases big : n ≤ mass part
  case neg => exact .inl (fund.trans (Nat.mul_le_mul_left _ (le_of_not_ge big)))
  have cut : ∀ t, tested a t → Reserved rows part t := by
    intro t good i v R on possible
    obtain ⟨S,l,le,w,off⟩ := cut₀ t good ((sub i).subset on) possible
    refine ⟨S,l,le,w,fun j m => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((sub j).length_le.trans (by rw [off j m]; exact le_rfl)))
  have limit (v) :
      (occurrences (fun i => (part i).toFinset) v).card / (mass part/n) < 2^(T^(2^depth a)) := by
    have cnt : (occurrences (fun i => (part i).toFinset) v).card ≤ p := by
      simpa using card_le_univ (occurrences (fun i => (part i).toFinset) v)
    have le : mass rows / start a g ≤ mass part := Nat.div_le_of_le_mul fund
    have step : p / (mass part/n) ≤ heightRatio a g n p (mass rows) := Nat.div_le_div_left (max_le (Nat.div_pos big hn)
      (Nat.div_le_div_right le)) (by omega)
    exact ((Nat.div_le_div_right cnt).trans step).trans_lt size
  obtain ⟨D,wide,q,out,projected,nd,valid,cap,selected,room⟩ :=
    realize hq ht safe ss inside free cut hn big limit
  let V := Σₗ v : Fin n, Fin (q v)
  let S := ∑ i, (out i).length
  have count : Fintype.card V * D ≤ charge (depth a) * S := by
    simpa only [V,S,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin] using room
  have upper : S ≤ mass part := sum_le_sum fun i _ => by simpa using (projected i).length_le
  have top : mass part ≤ mass rows := sum_le_sum fun i _ => (inside i).length_le
  right
  refine ⟨S,?_,upper.trans top,witness (by unfold charge ratio Price;positivity)
    nd valid hn big wide upper cap count⟩
  rw [scaleCost,mul_assoc]
  exact fund.trans (Nat.mul_le_mul_left _ selected)

end OnlineReachabilityPreservers.RankMesh
