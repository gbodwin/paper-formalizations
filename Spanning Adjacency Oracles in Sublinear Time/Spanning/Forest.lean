import Spanning.Graph

/-! The merge and query operations of §2.1, with labels giving an extensional
union-find state. The cost of implementing these operations is a separate obligation. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V}

structure State (V : Type) where
  saved : Graph V
  label : V → V

namespace State
def start : State V := ⟨∅, id⟩

def merge (s : State V) (e : V × V) : State V :=
  ⟨insert e s.saved, fun x => if s.label x = s.label e.2 then s.label e.1 else s.label x⟩

/-- Single-step histories. Failed and empty draws leave state unchanged. -/
inductive Built (G : Graph V) : State V → Prop
| init : Built G start
| add {s : State V} {e : V × V} :
    Built G s → e ∈ G → s.label e.1 ≠ s.label e.2 → Built G (s.merge e)

variable {s : State V}

theorem Built.subset (h : Built G s) : s.saved ⊆ G := by
  induction h with
  | init => exact empty_subset _
  | add _ he _ ih => exact insert_subset he ih

theorem merge_coarser (s : State V) (e : V × V) {x y : V} (h : s.label x = s.label y) :
    (s.merge e).label x = (s.merge e).label y := by simp [merge,h]

theorem Built.sound (h : Built G s) (x y : V) (q : s.label x = s.label y) :
    Reach s.saved x y := by
  induction h generalizing x y with
  | init =>
    change x = y at q
    exact q ▸ Reach.refl _ _
  | @add t e _ _ _ ih =>
    have old : ∀ u v, t.label u = t.label v → Reach (t.merge e).saved u v :=
      fun u v huv => (ih u v huv).mono (subset_insert _ _)
    have link : Reach (t.merge e).saved e.1 e.2 := Reach.edge (mem_insert_self _ _)
    simp only [merge] at q
    split at q <;> rename_i hx <;> split at q <;> rename_i hy
    · exact old _ _ (hx.trans hy.symm)
    · exact ((old _ _ hx).trans link.symm).trans (old _ _ q)
    · exact ((old _ _ q).trans link).trans (old _ _ hy.symm)
    · exact old _ _ q

theorem Built.same (h : Built G s) (e : V × V) (he : e ∈ s.saved) :
    s.label e.1 = s.label e.2 := by
  induction h with
  | init => exact False.elim (notMem_empty _ he)
  | @add t f _ _ _ ih =>
    rcases mem_insert.mp he with rfl|ho
    · simp [merge]
    · exact merge_coarser _ _ (ih ho)

def query (s : State V) (e : V × V) : Bool :=
  decide (e ∈ s.saved) || decide (s.label e.1 ≠ s.label e.2)

def output (G : Graph V) (s : State V) := G.filter fun e => s.query e

@[simp] theorem mem_output {e : V × V} :
    e ∈ output G s ↔ e ∈ G ∧ (e ∈ s.saved ∨ s.label e.1 ≠ s.label e.2) := by
  simp [output,query]

theorem Built.kept (h : Built G s) : s.saved ⊆ output G s :=
  fun _ he => mem_output.mpr ⟨h.subset he, .inl he⟩

/-- Printed p. 8, Lemma 2.4. No assumption on how well the samples performed. -/
theorem lemma_2_4 (h : Built G s) : Spans G (output G s) := by
  apply spans_of_edges (filter_subset _ _)
  intro e he
  by_cases eq : s.label e.1 = s.label e.2
  · exact (h.sound _ _ eq).mono h.kept
  · exact .edge (mem_output.mpr ⟨he, .inr eq⟩)

variable [Fintype V]
def roots (s : State V) : Finset V := univ.image s.label

theorem mem_roots (s : State V) (v : V) : s.label v ∈ s.roots :=
  mem_image_of_mem _ (mem_univ v)

theorem decrease (s : State V) (e : V × V) (hne : s.label e.1 ≠ s.label e.2) :
    (s.merge e).roots.card < s.roots.card := by
  have sub : (s.merge e).roots ⊆ s.roots.erase (s.label e.2) := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    simp only [merge]
    split
    · exact mem_erase.mpr ⟨hne,s.mem_roots _⟩
    · exact mem_erase.mpr ⟨by assumption,s.mem_roots _⟩
  exact lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem (s.mem_roots _))

theorem Built.budget (h : Built G s) :
    s.saved.card + s.roots.card ≤ Fintype.card V := by
  induction h with
  | init => simp [start,roots]
  | @add t e _ _ hn ih =>
    have a := decrease t e hn
    have b : (t.merge e).saved.card ≤ t.saved.card + 1 := card_insert_le _ _
    omega

theorem Built.forest_bound (h : Built G s) : s.saved.card ≤ Fintype.card V - 1 := by
  have a := h.budget
  by_cases hn : Nonempty V
  · obtain ⟨v⟩ := hn
    have : 0 < s.roots.card := card_pos.mpr ⟨_,s.mem_roots v⟩
    omega
  · have z : Fintype.card V = 0 := by
      apply Nat.eq_zero_of_not_pos
      exact fun hp => hn (Fintype.card_pos_iff.mp hp)
    omega

end State
end Spanning
