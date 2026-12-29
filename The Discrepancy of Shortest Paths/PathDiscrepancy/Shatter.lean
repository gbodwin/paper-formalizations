import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic

/-! arXiv:2401.15781v4, Definition 3.1, Definition 3.5 and §4. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*} [DecidableEq V]

/-- Every ordered pair occurring in a row determines the same contiguous subpath.
The singleton case is represented separately below. -/
def consistent (rows : Finset (List V)) (seg : V → V → List V) : Prop :=
  (∀ p ∈ rows, p.Nodup) ∧ (∀ u, seg u u = [u]) ∧
  ∀ (a b t : List V) (u v : V), (a ++ u :: (t ++ v :: b)) ∈ rows →
    seg u v = u :: (t ++ [v])

def traceSet (A : Finset V) (p : List V) : Finset V := A ∩ p.toFinset

private theorem firstHit (A : Finset V) (p : List V) :
    (∀ x ∈ p, x ∉ A) ∨ ∃ a u t, p = a ++ u :: t ∧ u ∈ A ∧ ∀ x ∈ a, x ∉ A := by
  induction p with
  | nil => simp
  | cons u p ih =>
    by_cases h : u ∈ A
    · exact .inr ⟨[], u, p, rfl, h, by simp⟩
    rcases ih with h' | ⟨a, v, t, rfl, hv, ha⟩
    · left
      simpa using And.intro h h'
    · exact .inr ⟨u :: a, v, t, rfl, hv, by simpa using And.intro h ha⟩

private theorem lastHit (A : Finset V) (p : List V) :
    (∀ x ∈ p, x ∉ A) ∨ ∃ t v b, p = t ++ v :: b ∧ v ∈ A ∧ ∀ x ∈ b, x ∉ A := by
  rcases firstHit A p.reverse with h | ⟨a, u, t, he, hu, ha⟩
  · left; simpa using h
  · refine .inr ⟨t.reverse, u, a.reverse, ?_, hu, by simpa using ha⟩
    simpa using congrArg List.reverse he

theorem trace_endpoints {rows : Finset (List V)} {seg : V → V → List V}
    (hc : consistent rows seg) (A : Finset V) {p : List V} (hp : p ∈ rows) :
    traceSet A p = ∅ ∨ ∃ u ∈ A, ∃ v ∈ A, traceSet A p = traceSet A (seg u v) := by
  rcases firstHit A p with h | ⟨a, u, t, rfl, hu, ha⟩
  · left; ext x
    simp only [traceSet, mem_inter, List.mem_toFinset, notMem_empty, iff_false]
    exact fun hx => h x hx.2 hx.1
  right
  refine ⟨u, hu, ?_⟩
  rcases lastHit A t with ht | ⟨s, v, b, rfl, hv, hb⟩
  · refine ⟨u, hu, ?_⟩
    rw [hc.2.1]
    ext x
    simp only [traceSet, mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons]
    grind
  · refine ⟨v, hv, ?_⟩
    rw [hc.2.2 a b s u v hp]
    ext x
    simp only [traceSet, mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons]
    grind

/-- Section 4, including the possible empty trace, missing in the displayed count. -/
theorem shatterBound {rows : Finset (List V)} {seg : V → V → List V}
    (hc : consistent rows seg) (A : Finset V) :
    (rows.image (traceSet A)).card ≤ A.card ^ 2 + 1 := by
  let f : V × V → Finset V := fun e => traceSet A (seg e.1 e.2)
  have sub : rows.image (traceSet A) ⊆ insert ∅ ((A ×ˢ A).image f) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    rcases trace_endpoints hc A hp with h | ⟨u, hu, v, hv, h⟩
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, h.symm⟩))
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  rw [sq, ← card_product]
  exact Nat.add_le_add_right card_image_le 1

/-- Restricting columns before taking traces does not change traces on retained columns. -/
theorem restrictedShatter {rows : Finset (List V)} {seg : V → V → List V}
    (hc : consistent rows seg) (A U : Finset V) (h : A ⊆ U) :
    (rows.image fun p => A ∩ traceSet U p).card ≤ A.card ^ 2 + 1 := by
  have eq : (fun p => A ∩ traceSet U p) = traceSet A := by
    funext p
    simp only [traceSet, ← inter_assoc, inter_eq_left.mpr h]
  rw [eq]
  exact shatterBound hc A

end PathDiscrepancy
