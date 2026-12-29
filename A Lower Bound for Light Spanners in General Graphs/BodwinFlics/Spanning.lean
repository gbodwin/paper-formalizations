import BodwinFlics.Statements
import LightSpanners.UnitCycleWeight
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
/-! §2.2. The unit spanning cycle, minimum tree, and heavy-edge contribution.
All weights here are defined on actual unordered vertex pairs. -/
namespace BodwinFlics
open SimpleGraph LightSpanners Finset
variable {N : ℕ}

theorem spanning_length (hN : 3 ≤ N) {a : Fin N} (p : (cycleGraph N).Walk a a)
    (hp : p.IsCycle) : N ≤ p.length := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  let G := cycleGraph (n+3)
  have step (x y : Fin (n+3)) (hx : x ∈ p.support) (hxy : G.Adj x y) :
      y ∈ p.support := by
    let q := p.rotate x hx
    have hq : q.IsCycle := (Walk.isCycle_rotate hx).mpr hp
    have hneigh : ({q.snd,q.penultimate} : Finset _) = G.neighborFinset x := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rw [mem_neighborFinset]
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact Walk.adj_snd hq.not_nil
        · exact (Walk.adj_penultimate hq.not_nil).symm
      · rw [card_pair hq.snd_ne_penultimate, card_neighborFinset_eq_degree]
        exact cycleGraph_degree_three_le.le
    have hy : y ∈ ({q.snd,q.penultimate} : Finset _) := by
      rw [hneigh,mem_neighborFinset]
      exact hxy
    apply (p.mem_support_rotate_iff x hx).mp
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact q.getVert_mem_support _
    · exact q.getVert_mem_support _
  have across {x y : Fin (n+3)} (q : G.Walk x y) (hx : x ∈ p.support) :
      y ∈ p.support := by
    induction q with
    | nil => exact hx
    | cons h q ih => exact ih (step _ _ hx h)
  have hall : (univ : Finset (Fin (n+3))) ⊆ p.support.tail.toFinset := by
    intro x _
    obtain ⟨q⟩ := cycleGraph_preconnected (n := n+3) a x
    have hx := across q p.start_mem_support
    rw [List.mem_toFinset]
    by_cases he : x = a
    · subst x
      exact p.end_mem_tail_support hp.not_nil
    · rw [← p.cons_tail_support] at hx
      exact (List.mem_cons.mp hx).resolve_left he
  have hc := (card_le_card hall).trans (List.toFinset_card_le _)
  simpa using hc

noncomputable def assembly (S : Finset (Sym2 (Fin N))) :=
  cycleGraph N ⊔ edgeGraph S

/-- Chords are loopless and disjoint from the spanning cycle. -/
def Chords (S : Finset (Sym2 (Fin N))) : Prop :=
  ∀ e ∈ S, ¬ e.IsDiag ∧ e ∉ (cycleGraph N).edgeSet

def weights (S : Finset (Sym2 (Fin N))) (s : ℝ) (e : Sym2 (Fin N)) : ℝ :=
  if e ∈ S then s else 1

theorem weights_ge {S : Finset (Sym2 (Fin N))} {s : ℝ} (hs : 1 ≤ s) (e) :
    1 ≤ weights S s e := by
  unfold weights
  split <;> first | exact hs | exact le_rfl

theorem sc_weight {S : Finset (Sym2 (Fin N))} (hc : Chords S) (s : ℝ)
    {e} (he : e ∈ (cycleGraph N).edgeSet) : weights S s e = 1 :=
  by simp [weights, show e ∉ S from fun h => (hc _ h).2 he]

theorem unit_spanning (hN : 3 ≤ N) {S : Finset (Sym2 (Fin N))} (hc : Chords S)
    {s : ℝ} (hs : 1 ≤ s) : Nonempty (UnitSpanningCycle (assembly S) (weights S s)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  let q := cycleGraph.cycle (n := n)
  have h : cycleGraph (n+3) ≤ assembly S := le_sup_left
  refine ⟨⟨0, q.mapLe h, ?_, ?_, fun e _ => weights_ge hs e⟩⟩
  · refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨cycleGraph.isCycle_cycle.mapLe h, ?_⟩
    simp [q]
  · intro e he
    exact sc_weight hc s (q.edges_subset_edgeSet (by simpa using he))

attribute [local instance] Classical.propDecidable

theorem heavy_lower {S : Finset (Sym2 (Fin N))} (hc : Chords S)
    {s : ℝ} (hs : 1 ≤ s) :
    (S.card:ℝ) * s ≤ totalWeight (assembly S) (weights S s) := by
  have hsub : S ⊆ (assembly S).edgeFinset := by
    intro e he
    rw [mem_edgeFinset,assembly,edgeSet_sup]
    exact Or.inr ((mem_edgeGraph _ _).mpr ⟨he,(hc _ he).1⟩)
  calc
    _ = ∑ _e ∈ S, s := by simp
    _ = ∑ e ∈ S, weights S s e := sum_congr rfl (fun _ he => by simp [weights,he])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ =>
      zero_le_one.trans (weights_ge hs e))

/-- Lemma 11 before asymptotic substitution. If a fraction 1/F of m
heavy edges survive, their lightness is at least m·s/(F(N−1)). -/
theorem lemma11 (hN : 3 ≤ N) {S : Finset (Sym2 (Fin N))} (hc : Chords S)
    {s : ℝ} (hs : 1 ≤ s) {m F : ℝ} (hF : 0 ≤ F) (hkeep : m ≤ F * S.card) :
    ∃ X : Input N, X.G = assembly S ∧ X.w = weights S s ∧
      totalWeight X.T X.w = (N:ℝ)-1 ∧
      m * s ≤ F * ((N:ℝ)-1) * X.ratio X.G := by
  obtain ⟨C⟩ := unit_spanning hN hc hs
  obtain ⟨T,hT,hw⟩ := C.exists_mst_weight
  rw [Fintype.card_fin] at hw
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ)-1 := by linarith
  let X : Input N := ⟨assembly S,weights S s,fun e =>
    lt_of_lt_of_le zero_lt_one (weights_ge hs e),T,hT⟩
  refine ⟨X,rfl,rfl,hw,?_⟩
  have hr : ((N:ℝ)-1) * X.ratio X.G = totalWeight (assembly S) (weights S s) := by
    change ((N:ℝ)-1) * (totalWeight (assembly S) (weights S s) / totalWeight T (weights S s)) = _
    rw [hw, mul_div_cancel₀ _ hpos.ne']
  rw [mul_assoc, hr]
  exact (mul_le_mul_of_nonneg_right hkeep (zero_le_one.trans hs)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (heavy_lower hc hs) hF))

end BodwinFlics
