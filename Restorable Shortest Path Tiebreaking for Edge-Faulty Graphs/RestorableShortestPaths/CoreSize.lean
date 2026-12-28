import RestorableShortestPaths.CorePacking
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting the actual selected overlay (Theorem 26)

For a fixed target, count its distinct predecessors. Short index sequences
give at most one predecessor per source and code. Otherwise, for some k < f,
at least f−k failures can be dropped in a suffix query of length C^(2^k).
A greedy half-cover reduces that class to the k-failure bound. The resulting
parameter inequality holds for every positive integer C, so there is no
rounding loss that depends on the graph.
-/

namespace RestorableShortestPaths.Counting

universe u

variable {V : Type u} [Fintype V] {G : Graph V} {ρ : Family V} {s t x : V}
  {S : Finset V} {C f k K : Nat}

private noncomputable def fromCode (G : Graph V) (ρ : Family V) (s t : V)
    (I : List Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ F, Chain G ρ s t F I ∧ Ends (ρ F s t) x t)

private theorem fromCode_bound (G : Graph V) (ρ : Family V) (s t : V) (I : List Nat) :
    (fromCode G ρ s t I).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨F,hF,he⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨F',hF',he'⟩ := (Finset.mem_filter.mp hy).2
  obtain rfl := hF.unique hF'
  exact he.unique he'

private noncomputable def shortSet (G : Graph V) (ρ : Family V) (S : Finset V) (t : V)
    (C f : Nat) : Finset V := by
  classical
  exact S.biUnion fun s => (codes C f).biUnion (fromCode G ρ s t)

private theorem short_bound (G : Graph V) (ρ : Family V) (S : Finset V) (t : V)
    (hC : 0 < C) (f : Nat) :
    C * (shortSet G ρ S t C f).card ≤ codeFactor f * (S.card * radius C f) := by
  classical
  have hh : (shortSet G ρ S t C f).card ≤ S.card * (codes C f).card := by
    unfold shortSet
    apply Finset.card_biUnion_le_card_mul
    intro s _
    simpa using Finset.card_biUnion_le_card_mul (codes C f) (fromCode G ρ s t) 1
      (fun I _ => fromCode_bound G ρ s t I)
  calc
    _ ≤ C * (S.card * (codes C f).card) := Nat.mul_le_mul_left _ hh
    _ = S.card * (C * (codes C f).card) := by ac_rfl
    _ ≤ S.card * (codeFactor f * radius C f) := Nat.mul_le_mul_left _ (codes_bound hC f)
    _ = _ := by ac_rfl

private noncomputable def manySet (G : Graph V) (ρ : Family V) (t : V) (C k : Nat) :
    Finset V :=
  Finset.univ.filter (fun x => radius C k ≤ (support G ρ k t x).card)

private noncomputable def longSet (G : Graph V) (ρ : Family V) (t : V) (C f : Nat) :
    Finset V := by
  classical
  exact (Finset.range f).biUnion (manySet G ρ t C)

private theorem classify (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (C : Nat) (hx : x ∈ preds G ρ f S t) :
    x ∈ shortSet G ρ S t C f ∨ x ∈ longSet G ρ t C f := by
  classical
  obtain ⟨s,hS,F,hv,hf,hj,he⟩ := mem_preds.mp hx
  obtain ⟨F',I,hch,hl,hr',heq⟩ := chain_of_choice hr hs hi hv hf hj
  rw [← heq] at he
  by_cases hsmall : Small C f I
  · left
    exact Finset.mem_biUnion.mpr ⟨s,hS,Finset.mem_biUnion.mpr ⟨I,hsmall.mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,F',hch,he⟩⟩⟩
  · right
    have hlen := hch.length
    have hex : ∃ k < f, f ≤ k + high (radius C k) I := by
      by_contra! h
      exact hsmall ⟨by omega,h⟩
    obtain ⟨k,hk,hhigh⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hch.many_sources hr hs hi hc hl hr' he hhigh hk⟩⟩

def Bound (G : Graph V) (ρ : Family V) (f K : Nat) : Prop :=
  ∀ S t C, 0 < C →
    C * (preds G ρ f S t).card ≤ K * (Fintype.card V + S.card * radius C f)

private theorem many_bound (ih : Bound G ρ k K) (t : V) (hC : 0 < C) :
    C * (manySet G ρ t C k).card ≤ 6 * K * Fintype.card V := by
  classical
  let : Nonempty V := ⟨t⟩
  let B := manySet G ρ t C k
  obtain ⟨S,hS,hcover⟩ := half_cover (support G ρ k t) B (radius_pos hC k)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hsub : covered (support G ρ k t) B S ⊆ preds G ρ k S t := by
    intro x hx
    obtain ⟨_,z,hz,hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨s,hs,hpred⟩ := mem_support.mp hxz
    obtain rfl := Finset.mem_singleton.mp hs
    exact mem_preds.mpr ⟨s,hz,hpred⟩
  have hcnt := Finset.card_le_card hsub
  calc
    _ ≤ C * (2 * (preds G ρ k S t).card) :=
      Nat.mul_le_mul_left _ (hcover.trans (Nat.mul_le_mul_left _ hcnt))
    _ = 2 * (C * (preds G ρ k S t).card) := by ac_rfl
    _ ≤ 2 * (K * (Fintype.card V + S.card * radius C k)) :=
      Nat.mul_le_mul_left _ (ih S t C hC)
    _ ≤ 2 * (K * (3 * Fintype.card V)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by
      rw [show 6 = 2 * 3 by decide]
      ac_rfl

private theorem long_bound (ih : ∀ k < f, Bound G ρ k K) (t : V) (hC : 0 < C) :
    C * (longSet G ρ t C f).card ≤ f * (6 * K * Fintype.card V) := by
  classical
  unfold longSet
  apply (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.range f, 6 * K * Fintype.card V :=
      Finset.sum_le_sum (fun k hk => many_bound (ih k (Finset.mem_range.mp hk)) t hC)
    _ = _ := by simp

private theorem step (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (ih : ∀ k < f, Bound G ρ k K) :
    Bound G ρ f (codeFactor f + f * (6 * K)) := by
  classical
  intro S t C hC
  have hsub : preds G ρ f S t ⊆ shortSet G ρ S t C f ∪ longSet G ρ t C f :=
    fun _ hx => Finset.mem_union.mpr (classify hr hs hc hi C hx)
  have hcnt := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  apply (Nat.mul_le_mul_left C hcnt).trans
  rw [Nat.mul_add]
  apply (Nat.add_le_add (short_bound G ρ S t hC f) (long_bound ih t hC)).trans
  rw [Nat.add_mul,← Nat.mul_assoc f]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- A uniform constant for all budgets at most f. It is deliberately
explicit and is independent of the vertex and source counts. -/
def factor : Nat → Nat
  | 0 => 1
  | f+1 => factor f + (codeFactor (f+1) + (f+1) * (6 * factor f))

private theorem Bound.weaken (h : Bound G ρ k K) {K' : Nat} (hle : K ≤ K') : Bound G ρ k K' :=
  fun S t C hC => (h S t C hC).trans (Nat.mul_le_mul_right _ hle)

theorem bounds (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) : ∀ k ≤ f, Bound G ρ k (factor f) := by
  induction f with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact step (K := 0) hr hs hc hi (fun _ h => by omega)
  | succ f ih =>
    have hprev := ih (hr.lower (Nat.le_succ _)) (hs.lower (Nat.le_succ _))
      (hc.lower (Nat.le_succ _)) (hi.lower (Nat.le_succ _))
    intro k hk
    rw [factor]
    by_cases he : k = f+1
    · subst k
      exact (step hr hs hc hi (fun k h => hprev k (by omega))).weaken (Nat.le_add_left _ _)
    · exact (hprev k (by omega)).weaken (Nat.le_add_right _ _)

theorem parametric (hr : RPTS G f ρ) (hs : Stable G f ρ) (hc : FamilyConsistent G f ρ)
    (hi : SetIndexed G f ρ) (S : Finset V) (t : V) (C : Nat) (hC : 0 < C) :
    C * (preds G ρ f S t).card ≤ factor f * (Fintype.card V + S.card * C ^ (2 ^ f)) :=
  bounds hr hs hc hi f (Nat.le_refl _) S t C hC

end RestorableShortestPaths.Counting
