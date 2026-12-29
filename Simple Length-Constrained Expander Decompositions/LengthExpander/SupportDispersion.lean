import LengthExpander.RealUnionSparsity
import Mathlib.Combinatorics.Hall.Finite

/-! A direct integral dispersion on the nonisolated vertices of any finite graph.
Hall's condition follows because vertices isolated in the square on a subset
have distinct neighbors outside that subset. -/
namespace LengthExpander.Generic
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W]

def Close (H : SimpleGraph W) (x y : W) : Prop :=
  H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y ∧ x ≠ y

theorem support_injection (H : SimpleGraph W) :
    ∃ f : H.support → W, Function.Injective f ∧ ∀ x : H.support, Close H x (f x) := by
  classical
  let T (x : H.support) := univ.filter (Close H x)
  suffices h : ∀ S : Finset H.support, S.card ≤ (S.biUnion T).card by
    obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp h
    exact ⟨f,hi,fun x => (mem_filter.mp (hf x)).2⟩
  intro S
  let B := S.biUnion T
  have hb {x : H.support} (hx : x ∈ S) {y : W} (hy : Close H x y) : y ∈ B :=
    mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hex : ∀ x : H.support, ∃ y, H.Adj x y := fun x => x.property
  choose g hg using hex
  let f (x : H.support) : W := if x.val ∈ B then x.val else g x
  apply card_le_card_of_injOn f
  · intro x hx
    unfold f
    split
    · assumption
    · exact hb hx (Or.inl (hg x))
  · intro x hx y hy he
    by_contra hne
    have hn : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    unfold f at he
    split at he <;> split at he
    · exact hn he
    · rename_i _ h
      exact h (hb hx (Or.inl (by rw [he]; exact (hg y).symm)))
    · rename_i h _
      exact h (hb hy (Or.inl (by rw [← he]; exact (hg x).symm)))
    · rename_i _ h
      exact h (hb hx (Or.inr ⟨g x,hg x,by rw [he]; exact (hg y).symm,hn⟩))

theorem support_demand (H : SimpleGraph W) :
    ∃ B : Demand W, Respects B (fun _ => 1) ∧
      (∀ x y, 0 < B x y → Close H x y) ∧ demandSize B = Fintype.card H.support := by
  classical
  obtain ⟨f,hi,hf⟩ := support_injection H
  let B : Demand W := fun x y => if hx : x ∈ H.support then
    if f ⟨x,hx⟩ = y then 1 else 0 else 0
  have row (x : W) : (∑ y, B x y) = if x ∈ H.support then 1 else 0 := by
    by_cases hx : x ∈ H.support <;> simp [B,hx]
  have supp {x y} (h : 0 < B x y) : ∃ hx : x ∈ H.support, f ⟨x,hx⟩ = y := by
    by_cases hx : x ∈ H.support
    · refine ⟨hx,?_⟩
      by_contra hn
      simp [B,hx,hn] at h
    · simp [B,hx] at h
  refine ⟨B,⟨?_,?_⟩,?_,?_⟩
  · intro x
    rw [row]
    split <;> norm_num
  · intro y
    by_cases hy : ∃ x, 0 < B x y
    · obtain ⟨x,hx⟩ := hy
      obtain ⟨hx',he⟩ := supp hx
      rw [sum_eq_single x]
      · simp [B,hx',he]
      · intro z _ hn
        by_contra hz
        obtain ⟨hz',he'⟩ := supp (Nat.pos_of_ne_zero hz)
        exact hn (congrArg Subtype.val (hi (he'.trans he.symm)))
      · simp
    · have hz : ∀ x, B x y = 0 := fun x => Nat.eq_zero_of_not_pos (fun hp => hy ⟨x,hp⟩)
      simp [hz]
  · intro x y h
    obtain ⟨hx,rfl⟩ := supp h
    exact hf ⟨x,hx⟩
  · simp only [demandSize,row]
    simp [Fintype.card_subtype]

theorem acyclic_size {H : SimpleGraph W} (h : H.IsAcyclic) :
    H.edgeFinset.card ≤ Fintype.card W := by
  classical
  cases isEmpty_or_nonempty W with
  | inl he =>
    have hb : H = ⊥ := by ext v; exact isEmptyElim v
    simp [hb]
  | inr hn =>
    obtain ⟨T,hT,_,ht⟩ := (connected_top : (⊤ : SimpleGraph W).Connected).exists_isTree_le_of_le_of_isAcyclic le_top h
    have hm : H.edgeFinset.card ≤ T.edgeFinset.card := card_le_card (by simpa using hT)
    have := ht.card_edgeFinset
    omega

def ForestBound (H : SimpleGraph W) (K : ℕ) : Prop :=
  ∃ P : Fin K → SimpleGraph W, (∀ i, (P i).IsAcyclic) ∧
    ∀ x y, H.Adj x y → ∃ i, (P i).Adj x y

theorem forest_support {H : SimpleGraph W} {K : ℕ} (h : ForestBound H K) :
    H.edgeFinset.card ≤ K * Fintype.card H.support := by
  classical
  obtain ⟨P,ha,hc⟩ := h
  let F := fun i => (P i).induce H.support
  have hsub : (H.induce H.support).edgeFinset ⊆ univ.biUnion (fun i => (F i).edgeFinset) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : (H.induce H.support).Adj x y := by simpa using he
      obtain ⟨i,hi⟩ := hc x y hxy
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_edgeFinset.mpr hi⟩
  have hh := (card_le_card hsub).trans card_biUnion_le
  have hl : (∑ i, (F i).edgeFinset.card) ≤ ∑ _ : Fin K, Fintype.card H.support :=
    sum_le_sum fun i _ => acyclic_size ((ha i).induce _)
  rw [card_edgeFinset_induce_support] at hh
  simpa using hh.trans hl

end LengthExpander.Generic
