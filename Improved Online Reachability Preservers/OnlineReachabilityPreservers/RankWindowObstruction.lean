import OnlineReachabilityPreservers.RankWindowParameters
import OnlineReachabilityPreservers.RankWindowBridges

/-! The universal local premise of the two-score reduction fails.
This makes no claim against the existence of a good choice of repair
or against the cleaning conclusion of Lemma 23. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
open Finset

theorem Plan.injective {g : Plan} (long : ∀ i, 2 ≤ (g.rows i).length) :
    Function.Injective g.rows := by
  intro i j eq
  by_contra ne
  have card : (g.rows i).toFinset.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have u := List.mem_toFinset.mp hx
    have v := List.mem_toFinset.mp hy
    exact g.linear ne u (eq ▸ u) v (eq ▸ v)
  rw [List.toFinset_card_of_nodup (g.simple i)] at card
  have := long i
  omega

/-- For every proposed pair of constants even the identity repair of
some simple, linear, half-six-free family fails the test on one row.
The width is the floor of the actual input mean. -/
theorem no_uniform_row_packing (c r : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∃ rows : Fin p → List (Fin n),
      Function.Injective rows ∧ (∀ i, 2 ≤ (rows i).length ∧ (rows i).Nodup) ∧
      n ≤ ∑ i, (rows i).length ∧ p ≤ ∑ i, (rows i).length ∧
      HalfBridgeFree (SourceAudit.BeforeIn rows) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) ∧
      (∀ P z B, ¬ SharedDeparture rows P z B) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤
        10 * (∑ i, (rows i).length) ∧
      ∃ i, ¬ HalfSixRowPacking rows i ((∑ j, (rows j).length)/p) c r := by
  obtain ⟨g,main,pad,fail⟩ := Plan.construction c r
  have sizes (i : g.I) : 2 ≤ (g.rows i).length := by
    rw [g.lengths]
    split_ifs <;> omega
  have total := g.total
  have paths : g.p ≤ ∑ i, (g.rows i).length := by
    have : 2 ≤ g.p := by unfold Plan.p;omega
    omega
  have vertices : g.n ≤ ∑ i, (g.rows i).length := by
    unfold Plan.p at total
    unfold Plan.n
    omega
  have count : (univ.filter fun i => g.rows i ≠ []).card ≤ g.p :=
    (card_filter_le ..).trans (by simp [Plan.I])
  have credit : (∑ i, (g.rows i).length) + (univ.filter fun i => g.rows i ≠ []).card ≤
      10 * (∑ i, (g.rows i).length) := by omega
  exact ⟨g.n,g.p,by unfold Plan.n;omega,by unfold Plan.p;omega,g.rows,Plan.injective sizes,
    fun i => ⟨sizes i,g.simple i⟩,vertices,paths,g.free,g.linear,g.safe,credit,g.main,fail⟩

end OnlineReachabilityPreservers.RankWindows
