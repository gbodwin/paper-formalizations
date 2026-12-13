import OnlineReachabilityPreservers.RankPrefixSelect
import OnlineReachabilityPreservers.TerminalScheduleOutput

/-! Combine the sorted offsets with a gap between terminal visits.
The preliminary pruning uses only the given half exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SortedTerminal
open Finset Detour Comparison RowBand
open TerminalSequence (depth fee finalLoss Select)
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T r : ℕ} {rows : Family n p}

def exponent (a : ℕ) := 2^depth a
def pruning (g : ℕ) := ((4*g)^2)^g
def selection (a T : ℕ) := RankPrefix.budget (depth a) T * 5^(depth a+1)
def cost (a g T : ℕ) := 4*fee a*pruning g*selection a T
def loss (a g T r : ℕ) := finalLoss (a+g) (cost a g T) r

theorem positive (a : ℕ) (ht : 0 < T) : 0 < selection a T := by
  unfold selection RankPrefix.budget
  have := Nat.factorial_pos (depth a)
  positivity

/-- For k = a+g+4 one can discard g of the latest candidate indices
by first removing cycles of at most g+1 comparisons. -/
theorem indexed (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (a+g+4))
    (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (lo : 2 ≤ a+g)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (hr : 0 < r)
    (ht : 0 < T) (room : WindowRange.Room n p (mass rows) (a+g) (cost a g T) r)
    (size : p < 2^(T^exponent a)) :
    Clean n p (a+g+4) (mass rows) (loss a g T r) := by
  have strategy : Select (depth a) (2^(T^exponent a)) (selection a T) :=
    fun sets A B order top hn dense mass => RankPrefix.select sets A B order top hn dense mass ht
  refine TerminalSequence.with_selection (a:=a) (g:=g) (F:=pruning g) strategy
    (positive a ht) (by unfold pruning; positivity) ?_ ss free lo hn hp pos hr room size
  intro part simple good
  exact eliminate_half_cycles part simple pg (fun _ le => good (le.trans fit))

theorem literal (valid : LiteralHalf (a+g+4) rows)
    (pg : 0 < g) (fit : g*(g+1)+1 ≤ a+g+4) (lo : 2 ≤ a+g)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (hr : 0 < r) (ht : 0 < T) (room : WindowRange.Room n p (mass rows) (a+g) (cost a g T) r)
    (size : p < 2^(T^exponent a)) :
    WindowRange.Output n p (a+g+4) (mass rows) (18 * loss a g T r) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=loss a g T r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by omega) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 pg fit lo hn hp (hn.trans_le dense)
        hr ht room size)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.SortedTerminal
