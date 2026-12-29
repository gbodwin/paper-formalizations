import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! For each layer, a predecessor can omit any previously covered
element. The possible omitted subsets enforce a population bound. -/
namespace GreedyShortcuts.LayerAvoidance

open Finset
variable {U W : Type*}
variable (vertices : Finset W) (rank : W → ℕ) (population : W → Finset U)

def CanAvoid : Prop :=
  ∀ v ∈ vertices, 0 < rank v → ∀ u ∈ population v,
    ∃ w ∈ vertices, rank w + 1 = rank v ∧ population w ⊆ population v ∧ u ∉ population w

theorem population_card_lower
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population)
    {v : W} (hv : v ∈ vertices) : rank v + 1 ≤ (population v).card := by
  have hind : ∀ n, ∀ v ∈ vertices, rank v = n → n + 1 ≤ (population v).card := by
    intro n
    induction n with
    | zero =>
      intro v hv _
      exact Finset.card_pos.mpr (hpop v hv)
    | succ n ih =>
      intro v hv hr
      obtain ⟨u,hu⟩ := hpop v hv
      obtain ⟨w,hw,hrw,hsub,hnot⟩ := havoid v hv (by omega) u hu
      have hcard := ih w hw (by omega)
      have hlt : (population w).card < (population v).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun he => hnot (he.symm ▸ hu)⟩)
      omega
  exact hind _ v hv rfl

theorem avoid_finset
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population)
    (X : Finset U) {v : W} (hv : v ∈ vertices) (hsize : X.card ≤ rank v) :
    ∃ w ∈ vertices, rank w + X.card = rank v ∧
      population w ⊆ population v ∧ Disjoint (population w) X := by
  classical
  induction X using Finset.induction_on generalizing v with
  | empty =>
    exact ⟨v,hv,by simp⟩
  | @insert u X hnew ih =>
    rw [Finset.card_insert_of_notMem hnew] at hsize
    have hpred : ∃ w ∈ vertices, rank w + 1 = rank v ∧
        population w ⊆ population v ∧ u ∉ population w := by
      by_cases hu : u ∈ population v
      · exact havoid v hv (by omega) u hu
      · obtain ⟨a,ha⟩ := hpop v hv
        obtain ⟨w,hw,hr,hsub,_⟩ := havoid v hv (by omega) a ha
        exact ⟨w,hw,hr,hsub,fun hm => hu (hsub hm)⟩
    obtain ⟨w,hw,hr,hsub,hn⟩ := hpred
    obtain ⟨z,hz,hrz,hsubz,hd⟩ := ih hw (by omega)
    refine ⟨z,hz,?_,hsubz.trans hsub,?_⟩
    · rw [Finset.card_insert_of_notMem hnew]
      omega
    · apply Finset.disjoint_left.mpr
      intro a ha hX
      rcases Finset.mem_insert.mp hX with rfl | hx
      · exact hn (hsubz ha)
      · exact Finset.disjoint_left.mp hd ha hx

/-- The count can use just the possible endpoints of the descents. -/
theorem avoidance_binomial_bound_by_endpoints
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population)
    {v : W} (hv : v ∈ vertices) {q : ℕ} (hq : q ≤ rank v)
    (endpoints : Finset W)
    (hEnds : ∀ w ∈ vertices, rank w + q = rank v → w ∈ endpoints) :
    (population v).card.choose q ≤
      endpoints.card * ((population v).card - (rank v - q + 1)).choose q := by
  classical
  let earlier := vertices.filter (fun w => rank w + q = rank v ∧ population w ⊆ population v)
  let omitted (w : W) := (population v \ population w).powersetCard q
  have hcover : (population v).powersetCard q ⊆ earlier.biUnion omitted := by
    intro X hX
    obtain ⟨hXsub,hXcard⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨w,hw,hr,hsub,hd⟩ := avoid_finset vertices rank population hpop havoid X hv (hXcard.symm ▸ hq)
    have hearly : w ∈ earlier := Finset.mem_filter.mpr ⟨hw,hXcard ▸ hr,hsub⟩
    have hkeep : X ⊆ population v \ population w := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hXsub ha,fun hm => Finset.disjoint_left.mp hd hm ha⟩
    exact Finset.mem_biUnion.mpr ⟨w,hearly,Finset.mem_powersetCard.mpr ⟨hkeep,hXcard⟩⟩
  rw [← Finset.card_powersetCard]
  calc
    _ ≤ (earlier.biUnion omitted).card := Finset.card_le_card hcover
    _ ≤ ∑ w ∈ earlier, (omitted w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ earlier, ((population v).card - (rank v - q + 1)).choose q := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hW,hr,hpopsub⟩ := Finset.mem_filter.mp hw
      have hcount := population_card_lower vertices rank population hpop havoid hW
      dsimp only [omitted]
      rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset hpopsub]
      exact Nat.choose_le_choose q (Nat.sub_le_sub_left (by omega) _)
    _ = earlier.card * ((population v).card - (rank v - q + 1)).choose q := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (by
      intro w hw
      obtain ⟨hw,hr,_⟩ := Finset.mem_filter.mp hw
      exact hEnds w hw hr))

theorem avoidance_binomial_bound
    (hpop : ∀ v ∈ vertices, (population v).Nonempty)
    (havoid : CanAvoid vertices rank population)
    {v : W} (hv : v ∈ vertices) {q : ℕ} (hq : q ≤ rank v) :
    (population v).card.choose q ≤
      vertices.card * ((population v).card - (rank v - q + 1)).choose q :=
  avoidance_binomial_bound_by_endpoints vertices rank population hpop havoid hv hq vertices
    (fun _ hw _ => hw)

end GreedyShortcuts.LayerAvoidance
