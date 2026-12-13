import OnlineReachabilityPreservers.WindowPairCleaning

/-! Lemma 23 at half cutoff nine with square-root logarithmic loss.
The output averages are used throughout. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p M t : ℕ} {rows : Family n p}

def levels (d : ℕ) := Nat.sqrt (Nat.log 2 d) + 1

theorem level_bound (d : ℕ) : d < 2^(levels d * levels d) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))

theorem literal (valid : LiteralHalf 9 rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (fit : Room n p (mass rows) t) (ht : 0 < t)
    (size : p / max 1 (mass rows / 114688 / n) < 2^(t*t)) :
    TerminalNine.Output n p (mass rows) (18 * cost t) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=cost t) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense) fit ht size)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

/-- Uniform in all ordered families at these budgets. Inputs may have empty
and repeated lists. Output paths need not be pairwise distinct. -/
theorem narrow (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) (few : p^3 ≤ n^2) :
    Clean n p 9 (mass rows) (cost (levels p)) :=
  indexed ss free hn hp pos (.inl few) (Nat.succ_pos _) ((Nat.div_le_self ..).trans_lt (level_bound p))

theorem indexed_maximum (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2) :
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 9 ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 9 →
        mass other ≤ mass rows) ∧ Clean n p 9 (mass rows) (cost (levels p)) := by
  obtain ⟨rows,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p 9 true hn hp
  exact ⟨rows,ss,ok,top,narrow ss ok hn hp (hn.trans_le dense) few⟩

/-- Exactly p distinct nonempty paths are feasible. The comparison mass
is the exact half maximum with those budgets. -/
theorem maximum (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2) :
    ∃ H, HalfMaximum n p 9 H ∧ TerminalNine.Output n p H (18 * cost (levels p)) := by
  obtain ⟨H,top,dense,_⟩ := half_exists (k:=9) hp (NarrowBudget.feasible few)
  obtain ⟨rows,valid,eq⟩ := top.1
  subst H
  exact ⟨_,top,literal valid hn hp dense (.inl few) (Nat.succ_pos _)
    ((Nat.div_le_self ..).trans_lt (level_bound p))⟩

end OnlineReachabilityPreservers.WindowPair
