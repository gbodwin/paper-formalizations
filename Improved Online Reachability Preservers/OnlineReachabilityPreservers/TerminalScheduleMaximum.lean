import OnlineReachabilityPreservers.TerminalScheduleRate

/-! Quantified loss for indexed and distinct inputs and their maxima.
Choose the same scale for every vertex budget in the stated range. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p h T r : ℕ} {rows : Family n p}

theorem literal (valid : LiteralHalf (h+4) rows) (lo : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (hr : 0 < r) (ht : 0 < T) (fit : WindowRange.Room n p (mass rows) h (charge h T) r)
    (size : p < 2^(T^exponent h)) :
    WindowRange.Output n p (h+4) (mass rows) (18 * loss h T r) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=loss h T r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by omega) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 lo hn hp (hn.trans_le dense)
        hr ht fit size)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

theorem indexed_maximum (lo : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (few : p^3 ≤ r*n^2) (ht : 0 < T) (size : p < 2^(T^exponent h)) :
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) (h+4) ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) (h+4) →
        mass other ≤ mass rows) ∧ Clean n p (h+4) (mass rows) (loss h T r) := by
  obtain ⟨rows,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p (h+4) true hn hp
  exact ⟨rows,ss,ok,top,indexed ss ok lo hn hp (hn.trans_le dense) hr ht (.inl few) size⟩

theorem maximum (lo : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Family n p, LiteralHalf (h+4) rows)
    (hr : 0 < r) (few : p^3 ≤ r*n^2) (ht : 0 < T) (size : p < 2^(T^exponent h)) :
    ∃ H, HalfMaximum n p (h+4) H ∧ WindowRange.Output n p (h+4) H (18 * loss h T r) := by
  obtain ⟨H,top,dense,_⟩ := half_exists hp feasible
  obtain ⟨rows,valid,eq⟩ := top.1
  subst H
  exact ⟨_,top,literal valid lo hn hp dense hr ht (.inl few) size⟩

/-- For every fixed cutoff and positive multiplier the distinct maximum
is within a sublogarithmic factor of the cleaned witness. -/
theorem uniform (lo : 2 ≤ h) (hr : 0 < r) (C : ℕ) :
    ∃ P, ∀ p ≥ P, 0 < p → ∃ B, C*B ≤ Nat.log 2 p ∧
      ∀ n, 0 < n → p^3 ≤ r*n^2 → (∃ rows : Family n p, LiteralHalf (h+4) rows) →
        ∃ H, HalfMaximum n p (h+4) H ∧ WindowRange.Output n p (h+4) H B := by
  obtain ⟨P,large⟩ := sublog h r (C*18)
  refine ⟨P,fun p high hp => ?_⟩
  obtain ⟨T,ht,size,le⟩ := large p high
  rw [mul_assoc] at le
  exact ⟨_,le,fun n hn few feasible => maximum lo hn hp feasible hr few ht size⟩

/-- At p³ ≤ n² feasibility follows without a separate assumption. -/
theorem narrow (lo : 2 ≤ h) (C : ℕ) :
    ∃ P, ∀ p ≥ P, 0 < p → ∃ B, C*B ≤ Nat.log 2 p ∧
      ∀ n, 0 < n → p^3 ≤ n^2 →
        ∃ H, HalfMaximum n p (h+4) H ∧ WindowRange.Output n p (h+4) H B := by
  obtain ⟨P,large⟩ := uniform lo (by decide : 0 < 1) C
  refine ⟨P,fun p high hp => ?_⟩
  obtain ⟨B,le,good⟩ := large p high hp
  exact ⟨B,le,fun n hn few =>
    good n hn (by simpa only [one_mul] using few) (NarrowBudget.feasible few)⟩

end OnlineReachabilityPreservers.TerminalSequence
