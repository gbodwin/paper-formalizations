import Restoration.Walk
import Mathlib.Combinatorics.Hall.Finite

/-! Sections 4.2 and 6.1. The neighborhood records first faults in the
original F, even when the generating faults range over a different set. -/

namespace Restoration

open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {x y : V} {d : ℝ} {F D A S : Finset E} {e b : E}

/-- A shortcut through e whose first fault from x is b. -/
def Base (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e b : E) : Prop :=
  b ∈ F ∧ ∃ u v a c P Q, Step G b u v ∧ Walk G x u a P ∧ Disjoint P F ∧
    Walk G v y c Q ∧ a + G.w b + c < d ∧ e ∈ P ∪ insert b Q

def neighbors (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e : E) : Finset E :=
  F.filter (Base G F x y d e)

@[simp] theorem mem_neighbors : b ∈ neighbors G F x y d e ↔ Base G F x y d e b :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.1, h⟩⟩

theorem neighbors_sub (G : Graph V E) (F : Finset E) (x y : V) (d : ℝ) (e : E) :
    neighbors G F x y d e ⊆ F :=
  filter_subset _ _

def swapSet (D A : Finset E) (N : E → Finset E) := (D \ A) ∪ A.biUnion N

theorem swapSet_sub {N : E → Finset E} (hs : D ⊆ S) (hN : ∀ e, N e ⊆ S) :
    swapSet D A N ⊆ S :=
  union_subset (Subset.trans sdiff_subset hs) (biUnion_subset_iff_forall_subset.mpr
    (fun a _ => hN a))

theorem swapSet_shrinks {N : E → Finset E} (ha : A ⊆ D)
    (h : (A.biUnion N).card < A.card) : (swapSet D A N).card < D.card := by
  have u := card_union_le (D \ A) (A.biUnion N)
  have v := card_sdiff_add_card_eq_card ha
  unfold swapSet
  omega

/-- Lemma 20. No minimality or containment of D in F is needed.
The old path itself avoids the new set by swapSet_avoids below. -/
theorem lemma20 (hf : Bound G F x y d) (hd : Bound G D x y d) (A : Finset E) :
    Bound G (swapSet D A (neighbors G F x y d)) x y d := by
  intro r U p hp
  by_contra! shorter
  have hfault : ¬ Disjoint U F := fun h => shorter.not_ge (hf p h)
  have hdeleted : ¬ Disjoint U D := fun h => shorter.not_ge (hd p h)
  obtain ⟨e, he, hed⟩ := not_disjoint_iff.mp hdeleted
  have hn := disjoint_left.mp hp he
  have hae : e ∈ A := by
    by_contra heA
    exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hed, heA⟩))
  obtain ⟨b, hb, u, v, a, c, P, Q, step, pa, free, pc, hr, hU⟩ := p.first hfault
  subst U
  have hbase : Base G F x y d e b :=
    ⟨hb, u, v, a, c, P, Q, step, pa, free, pc, hr ▸ shorter, he⟩
  have hin : b ∈ P ∪ insert b Q := mem_union_right _ (mem_insert_self _ _)
  exact disjoint_left.mp hp hin (mem_union_right _
    (mem_biUnion.mpr ⟨e, hae, mem_neighbors.mpr hbase⟩))

theorem swapSet_avoids (hf : Disjoint S F) (hd : Disjoint S D)
    (A : Finset E) (x y : V) (d : ℝ) (G : Graph V E) :
    Disjoint S (swapSet D A (neighbors G F x y d)) :=
  disjoint_union_right.mpr ⟨Disjoint.mono_right sdiff_subset hd,
    Disjoint.mono_right (biUnion_subset_iff_forall_subset.mpr
      (fun e _ => neighbors_sub G F x y d e)) hf⟩

def Expands (D : Finset E) (N : E → Finset E) : Prop :=
  ∀ A ⊆ D, A.card ≤ (A.biUnion N).card

def Saturates (D : Finset E) (N : E → Finset E) : Prop :=
  ∃ f : ↥D → E, Function.Injective f ∧ ∀ e : ↥D, f e ∈ N e

/-- Lemmas 9 and 19, using the finite marriage theorem from mathlib. -/
theorem hall_iff (D : Finset E) (N : E → Finset E) : Expands D N ↔ Saturates D N := by
  rw [Saturates, ← all_card_le_biUnion_card_iff_existsInjective' (fun e : ↥D => N e)]
  constructor
  · intro h A
    have hs : A.image (fun e : ↥D => e.val) ⊆ D := by
      intro a ha
      obtain ⟨e, _, rfl⟩ := mem_image.mp ha
      exact e.property
    have he := h _ hs
    rw [card_image_of_injective _ Subtype.val_injective] at he
    refine he.trans (card_le_card ?_)
    intro b hb
    obtain ⟨e, heA, heb⟩ := mem_biUnion.mp hb
    obtain ⟨i, hiA, rfl⟩ := mem_image.mp heA
    exact mem_biUnion.mpr ⟨i, hiA, heb⟩
  · intro h A ha
    let T := A.subtype (fun e => e ∈ D)
    have he := h T
    have hc : T.card = A.card := by
      unfold T
      rw [card_subtype, filter_true_of_mem (fun _ he => ha he)]
    have hs : T.biUnion (fun e => N e.val) ⊆ A.biUnion N := by
      intro b hb
      obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨e.val, mem_subtype.mp he, hbe⟩
    exact hc ▸ he.trans (card_le_card hs)

/-- The minimum-cardinality consequence on page 12, with path support S. -/
theorem min_saturates (hf : Bound G F x y d) (hd : Bound G D x y d)
    (free : Disjoint S F) (valid : Disjoint S D)
    (minimum : ∀ T, Disjoint S T → Bound G T x y d → D.card ≤ T.card) :
    Saturates D (neighbors G F x y d) := by
  apply (hall_iff _ _).mp
  intro A ha
  by_contra! fail
  exact (swapSet_shrinks ha fail).not_ge
    (minimum _ (swapSet_avoids free valid A x y d G) (lemma20 hf hd A))

theorem Saturates.count {N : E → Finset E} (h : Saturates D N)
    (covered : ∀ e ∈ D, N e ⊆ S) : D.card ≤ S.card := by
  obtain ⟨f, inj, hf⟩ := h
  have hs : D.attach.image f ⊆ S := by
    intro b hb
    obtain ⟨e, _, rfl⟩ := mem_image.mp hb
    exact covered e e.property (hf e)
  simpa only [card_image_of_injective _ inj, card_attach] using card_le_card hs

end
end Restoration
