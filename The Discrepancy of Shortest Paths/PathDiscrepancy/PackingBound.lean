import PathDiscrepancy.Certificates

/-! Vertex rather than edge count controls the metric entropy of the
long rows. This estimate holds at every restriction. -/
namespace PathDiscrepancy.Packing
open Finset Ordered
variable {V : Type*} [DecidableEq V] {p q : List V} {A : Finset (Sym2 V)}
variable {U : Finset V} {t : ℕ} {P : Finset (List V)}

def dist (A : Finset (Sym2 V)) (p q : List V) :=
  (active A p \ active A q).card + (active A q \ active A p).card

theorem loss {B C D : Finset (Sym2 V)} (sub : D ⊆ B) (more : D ⊆ C)
    (small : B.card ≤ D.card + 2*t) : (B \ C).card ≤ 2*t := by
  have s : B \ C ⊆ B \ D := by
    intro e he
    obtain ⟨m,n⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨m,fun x => n (more x)⟩
  apply (card_le_card s).trans
  rw [card_sdiff_of_subset sub]
  omega

theorem nearby (comp : Compatible p q) {x y : V} (a : cert A t p x y) (b : cert A t q x y) :
    dist A p q ≤ 4*t := by
  obtain ⟨r,rp,er,pr⟩ := a
  obtain ⟨s,sq,es,qs⟩ := b
  have same : active A r = active A s := by
    rcases comp r s x y rp sq er (.inl es) with eq|eq
    · rw [eq]
    rw [eq,active,active,reverse_row]
  have R := inside A rp
  have S := inside A sq
  rw [← same] at S qs
  have h := loss R S pr
  have g := loss S R qs
  unfold dist
  omega

theorem separated_bound (U : Finset V) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*t < dist A p q)
    (long : ∀ p ∈ P, 2*t ≤ (active A p).card) :
    P.card * t^2 ≤ U.card^2 := by
  classical
  have dis : Set.PairwiseDisjoint (P : Set (List V)) (tickets U A t) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro e a b
    exact (far _ hp _ hq ne).not_ge
      (nearby (comp _ hp _ hq) (mem_filter.mp a).2 (mem_filter.mp b).2)
  have inc : P.biUnion (tickets U A t) ⊆ U ×ˢ U :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have cap := card_le_card inc
  rw [card_biUnion dis,card_product,← pow_two] at cap
  apply le_trans _ cap
  rw [show P.card*t^2 = ∑ _ ∈ P, t^2 by simp]
  exact sum_le_sum fun p hp => ticket_count (nd p hp) (sub p hp) (long p hp)

theorem packing_bound (U : Finset V) (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (far : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4*t < dist A p q) :
    (P.card-1) * t^2 ≤ U.card^2 := by
  classical
  let B := P.filter (fun p => 2*t ≤ (active A p).card)
  have le : P.card ≤ B.card+1 := by
    by_cases h : ∀ p ∈ P, p ∈ B
    · exact Nat.le_succ_of_le (card_le_card h)
    push Not at h
    obtain ⟨p,hp,miss⟩ := h
    apply le_trans _ (card_insert_le p B)
    apply card_le_card
    intro q hq
    by_cases eq : q = p
    · exact mem_insert.mpr (.inl eq)
    have big := far q hq p hp eq
    have small : ¬ 2*t ≤ (active A p).card := fun a => miss (mem_filter.mpr ⟨hp,a⟩)
    have l := card_le_card (show active A p \ active A q ⊆ active A p from sdiff_subset)
    have r := card_le_card (show active A q \ active A p ⊆ active A q from sdiff_subset)
    unfold dist at big
    exact mem_insert_of_mem (mem_filter.mpr ⟨hq,by omega⟩)
  have subset : B ⊆ P := filter_subset _ _
  exact (Nat.mul_le_mul_right _ (show P.card-1 ≤ B.card by omega)).trans
    (separated_bound U (fun p hp => sub p (subset hp)) (fun p hp => nd p (subset hp))
      (fun p hp q hq => comp p (subset hp) q (subset hq))
      (fun p hp q hq => far p (subset hp) q (subset hq)) (fun _ hp => (mem_filter.mp hp).2))

end PathDiscrepancy.Packing
