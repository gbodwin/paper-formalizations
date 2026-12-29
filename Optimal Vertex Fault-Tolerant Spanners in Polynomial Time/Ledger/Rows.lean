import PolynomialVFT.Sweep
noncomputable section
namespace PolynomialVFT.Ledger
open Finset Relation Propagation
variable {V : Type} [DecidableEq V]
variable {U D : Finset (Node V)} {A : Finset (Arc V)} {a : Arc V} {z : State V}

/-- Only rows in D are stored and paid for. All nodes in U remain destinations.
Adapted from Sweep, Closure and Oracle for the smaller source set. -/
structure Rows (z : State V) (U D : Finset (Node V)) (A : Finset (Arc V)) : Prop where
  sources : D ⊆ U
  enumeration : z.domain.toFinset = D
  simple : z.domain.Nodup
  graph : Graph U A z.adj
  exactRows : ∀ s ∈ D, ∀ y, z.rows s y = true ↔ connected A s y
  fuel : ∀ s ∈ D, potential U z.adj (z.rows s) ≤ z.clock

def initRows (U D : Finset (Node V)) : State V :=
  { start D.toList with paid := 4*D.card*U.card }

def charge (U D : Finset (Node V)) (z : State V) :=
  z.paid + ∑ x ∈ D, 6*potential U z.adj (z.rows x)

theorem initRows_spec (h : D ⊆ U) :
    Rows (initRows U D) U D ∅ ∧ charge U D (initRows U D) = 4*D.card*U.card := by
  refine ⟨⟨h,by simp [initRows,start],D.nodup_toList,⟨empty_subset _,by simp [initRows,start]⟩,
    ?_,by simp [initRows,start,potential]⟩,by simp [charge,initRows,start,potential]⟩
  intro s _ y
  simp only [initRows,start,decide_eq_true_eq]
  constructor
  · rintro rfl
    exact .refl
  · intro hp
    rcases ReflTransGen.cases_tail hp with h | ⟨_,_,he⟩
    · exact h.symm
    · contradiction

theorem row (h : Rows z U D A) (ha : a ∈ U ×ˢ U) (s : Node V) (hs : s ∈ D) :
    (∀ y, (push z a).rows s y = true ↔ connected (insert a A) s y) ∧
    (refresh z.adj a z.clock (z.rows s)).2 + 6*potential U (push z a).adj ((push z a).rows s) ≤
      6*potential U z.adj (z.rows s) + 6 := by
  have hl : s ∈ z.domain := List.mem_toFinset.mp (h.enumeration.symm ▸ hs)
  simp only [push,lookup _ _ _ hl]
  exact propagation h.graph ha (h.sources hs) (h.exactRows s hs) (h.fuel s hs)

theorem pushRows (h : Rows z U D A) (ha : a ∈ U ×ˢ U) :
    Rows (push z a) U D (insert a A) ∧
    charge U D (push z a) ≤ charge U D z + (14*D.card+4) := by
  refine ⟨⟨h.sources,h.enumeration,h.simple,h.graph.next ha,fun s hs => (row h ha s hs).1,?_⟩,?_⟩
  · intro s hs
    change _ ≤ z.clock+1
    have := (row h ha s hs).2
    have := h.fuel s hs
    omega
  let f := fun x => refresh z.adj a z.clock (z.rows x)
  have hh : (sweep z.rows f z.domain).2 +
      (∑ s ∈ D, 6*potential U (push z a).adj ((push z a).rows s)) ≤
      (∑ s ∈ D, 6*potential U z.adj (z.rows s)) + 14*D.card := by
    rw [sweep_sum _ _ _ h.simple,h.enumeration,← sum_add_distrib]
    have hc : 14*D.card = ∑ _x ∈ D, (14 : ℕ) := by simp [mul_comm]
    rw [hc,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have ht := (row h ha x hx).2
    unfold f
    omega
  unfold charge
  change z.paid + (sweep z.rows f z.domain).2 + 4 + _ ≤ _
  omega

theorem feed (h : Rows z U D A) (B : Finset (Arc V)) (hb : B ⊆ U ×ˢ U) :
    Rows (B.toList.foldl push z) U D (A ∪ B) ∧
    charge U D (B.toList.foldl push z) ≤ charge U D z + (14*D.card+4)*B.card := by
  have aux (L : List (Arc V)) (hl : L.toFinset ⊆ U ×ˢ U) :
      Rows (L.foldl push z) U D (A ∪ L.toFinset) ∧
      charge U D (L.foldl push z) ≤ charge U D z + (14*D.card+4)*L.length := by
    induction L generalizing z A with
    | nil => simp [h]
    | cons a L ih =>
      rw [List.toFinset_cons,insert_subset_iff] at hl
      obtain ⟨hv,hc⟩ := pushRows h hl.1
      obtain ⟨hv',hc'⟩ := ih hv hl.2
      rw [List.toFinset_cons,union_insert,← insert_union,List.length_cons,List.foldl_cons]
      exact ⟨hv',hc'.trans (by rw [Nat.mul_succ];omega)⟩
  simpa using aux B.toList (by simpa)
end PolynomialVFT.Ledger
