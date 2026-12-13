import OnlineReachabilityPreservers.WindowRangeOutput

/-! The cost depends on the occupied mass. The two budget-only bounds
also apply to the exact distinct and indexed maxima. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowRange
open Comparison RowBand WindowPair
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M r t : ℕ} {rows : Family n p}

def Output (n p k M C : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Family v q, LiteralHalf k out ∧
    M ≤ C * mass out ∧ mass out ≤ M ∧ listOutputAverageCaps out

theorem literal (valid : LiteralHalf (h+4) rows) (lo : 3 ≤ h) (hi : h ≤ 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (hr : 0 < r) (ht : 0 < t) (fit : Room n p (mass rows) h t r)
    (size : ratio n p (mass rows) < 2^(t*t)) :
    Output n p (h+4) (mass rows) (18 * loss h t r) := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=loss h t r) rows valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by omega) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 lo hi hn hp (hn.trans_le dense)
        hr ht fit size)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

def scale (n p : ℕ) := p^3/n^2+1

theorem scale_fit (hn : 0 < n) (p : ℕ) : p^3 ≤ scale n p * n^2 := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ (pow_pos hn 2)).le

/-- All budgets. Empty and repeated input slots are permitted. -/
theorem all (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (lo : 3 ≤ h) (hi : h ≤ 6) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) :
    Clean n p (h+4) (mass rows) (loss h (levels (ratio n p (mass rows))) (scale n p)) :=
  indexed ss free lo hi hn hp pos (Nat.succ_pos _) (Nat.succ_pos _)
    (.inl (scale_fit hn p)) (level_bound _)

theorem all_literal (valid : LiteralHalf (h+4) rows) (lo : 3 ≤ h) (hi : h ≤ 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) :
    Output n p (h+4) (mass rows) (18 * loss h (levels (ratio n p (mass rows))) (scale n p)) :=
  literal valid lo hi hn hp dense (Nat.succ_pos _) (Nat.succ_pos _)
    (.inl (scale_fit hn p)) (level_bound _)

theorem indexed_maximum (lo : 3 ≤ h) (hi : h ≤ 6) (hn : 0 < n) (hp : 0 < p)
    (hr : 0 < r) (few : p^3 ≤ r*n^2) :
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) (h+4) ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) (h+4) →
        mass other ≤ mass rows) ∧ Clean n p (h+4) (mass rows) (loss h (levels p) r) := by
  obtain ⟨rows,ss,ok,top,dense,_⟩ := localOrderExtremal_isDense n p (h+4) true hn hp
  exact ⟨rows,ss,ok,top,indexed ss ok lo hi hn hp (hn.trans_le dense) hr
    (Nat.succ_pos _) (.inl few) ((ratio_le ..).trans_lt (level_bound _))⟩

theorem maximum (lo : 3 ≤ h) (hi : h ≤ 6) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Family n p, LiteralHalf (h+4) rows)
    (hr : 0 < r) (few : p^3 ≤ r*n^2) :
    ∃ H, HalfMaximum n p (h+4) H ∧ Output n p (h+4) H (18 * loss h (levels p) r) := by
  obtain ⟨H,top,dense,_⟩ := half_exists hp feasible
  obtain ⟨rows,valid,eq⟩ := top.1
  subst H
  exact ⟨_,top,literal valid lo hi hn hp dense hr (Nat.succ_pos _) (.inl few)
    ((ratio_le ..).trans_lt (level_bound _))⟩

/-- In the small-path range feasibility follows from the inequality. -/
theorem narrow (lo : 3 ≤ h) (hi : h ≤ 6) (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2) :
    ∃ H, HalfMaximum n p (h+4) H ∧ Output n p (h+4) H (18 * loss h (levels p) 1) :=
  maximum lo hi hn hp (NarrowBudget.feasible few) (by decide) (by simpa only [one_mul] using few)

end OnlineReachabilityPreservers.WindowRange
