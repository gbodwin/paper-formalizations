import Hierarchy.PromotionBuild
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {K R : ℕ}

/-- Repaired 3.1 with the original nested sampling distribution. Includes only
the new edges. The initial subgraph can use any consistent nearest-center rule
satisfying the one-step local alternative. -/
theorem expected_purchase (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 1) (L : ℕ)
    {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ q) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, Disjoint (P A B) (E A) ∧ Join G (subgraph G (E A ∪ P A B)) A B L 2 2) ∧
      avg univ q (fun A => avg A (r/q) (fun B => ((P A B).card:ℝ))) ≤
        6 * ((Fintype.card V:ℝ)*q*(q-r)/r) := by
  choose D inc cost fit using fun A B : Finset V => purchase (base A) B L
  refine ⟨fun A B => D A B \ E A,?_,?_⟩
  · intro A B
    refine ⟨sdiff_disjoint,?_⟩
    rw [union_sdiff_of_subset (inc A B)]
    exact fit A B
  calc
    _ ≤ avg (univ : Finset V) q (fun A =>
        6*avg A (r/q) (fun B => ((pairs G A B).card:ℝ))) := by
      apply mono hq.le hq'
      intro A _
      rw [← scale]
      apply mono (by positivity) ((div_le_one hq).mpr hr')
      intro B _
      have t := card_sdiff_add_card_eq_card (inc A B)
      have u := cost A B
      exact_mod_cast (show (D A B \ E A).card ≤ 6*(pairs G A B).card by omega)
    _ ≤ _ := by
      rw [scale]
      exact mul_le_mul_of_nonneg_left (by simpa using expected_pairs G univ hq hq' hr hr') (by norm_num)

def schedule (n K R : ℕ) := rate n R (sizeTerm n K R)

theorem expected_bill (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (R : ℕ) :
    chain (schedule (Fintype.card V) K R) K (fun s => (bill G K R s:ℝ)) ≤
      (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*sizeTerm (Fintype.card V) K R := by
  let n := Fintype.card V
  let Z := sizeTerm n K R
  let p := schedule n K R
  have hz : 0 < Z := by unfold Z n sizeTerm; positivity
  have per (i : ℕ) (hi : i ≤ K) :
      chain p K (fun s => (price G K R i s:ℝ)) ≤ Z := by
    rcases hi.eq_or_lt with rfl|l
    · exact last G hn hz (last_quota hn (by omega) R)
    exact before_last G hn hz l
  have tot : (∑ i ∈ range (K+1), chain p K (fun s => (price G K R i s:ℝ))) ≤
      ((K:ℝ)+1)*Z := by
    simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      sum_le_card_nsmul (range (K+1)) (fun i => chain p K (fun s => (price G K R i s:ℝ)))
        Z (fun i hi => per i (by simpa using hi))
  simp only [bill,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  rw [linear p K (fun s => ((K:ℝ)+2)*n + 5*(price G K R 1 s:ℝ))
      (fun s => ∑ i ∈ range (K+1), (price G K R i s:ℝ)),
    linear p K (fun _ => ((K:ℝ)+2)*n) (fun s => 5*(price G K R 1 s:ℝ)),
    constant,homogeneous p K 5 (fun s => (price G K R 1 s:ℝ)),
    sum_chain p K (K+1) (fun i s => (price G K R i s:ℝ))]
  change _ ≤ ((K:ℝ)+2)*n + ((K:ℝ)+6)*Z
  linarith only [tot,per 1 (by omega)]

/-- The randomized counterpart of 3.6 for the repaired eligibility test.
Every sample history yields the simultaneous stretch profile. Only the
edge bound is averaged. -/
theorem randomized_3_6 (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ K) (hr : 4 ≤ R) :
    ∃ S : History V → SimpleGraph V, (∀ s, Satisfies G (S s) K R 1) ∧
      chain (schedule (Fintype.card V) K R) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*sizeTerm (Fintype.card V) K R := by
  choose D cost fit using fun s => assemble (input G) s hk R
  refine ⟨fun s => (subgraph (input G) (D s)).simple,?_,?_⟩
  · intro s
    exact (fit s).some.satisfies (by decide) hk hr
  apply le_trans _ (expected_bill (input G) hn hk R)
  apply compare _ (rate_ok hn (by unfold sizeTerm; positivity) R)
  intro s
  exact Nat.cast_le.mpr ((edges _ _).trans (cost s))
end
end Hierarchy.Upper.Promote
