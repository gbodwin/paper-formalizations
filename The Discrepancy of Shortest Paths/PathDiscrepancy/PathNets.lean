import PathDiscrepancy.SparseBound

namespace PathDiscrepancy.Packing
open Finset Ordered
variable {V : Type*} [DecidableEq V] {P : Finset (List V)} {U : Finset V}
variable {A : Finset (Sym2 V)}

theorem maximal (A : Finset (Sym2 V)) (P : Finset (List V)) (t : ℕ) :
    ∃ Q ⊆ P, (∀ p ∈ Q, 2*t ≤ (active A p).card) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 4*t < dist A p q) ∧
      ∀ p ∈ P, 2*t ≤ (active A p).card → ∃ q ∈ Q, dist A p q ≤ 4*t := by
  classical
  let good := fun Q : Finset (List V) =>
    (∀ p ∈ Q, 2*t ≤ (active A p).card) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → 4*t < dist A p q)
  obtain ⟨Q,hQ,top⟩ := exists_max_image (P.powerset.filter good) card ⟨∅,by simp [good]⟩
  obtain ⟨sub,long,far⟩ := mem_filter.mp hQ
  refine ⟨Q,mem_powerset.mp sub,long,far,?_⟩
  intro p hp size
  by_contra! h
  have miss : p ∉ Q := fun m => by simpa [dist] using h p m
  have big : good (insert p Q) := by
    constructor
    · intro q mq
      rcases mem_insert.mp mq with rfl|m
      · exact size
      exact long _ m
    intro q mq r mr ne
    rcases mem_insert.mp mq with rfl|m
    · rcases mem_insert.mp mr with eq|n
      · exact (ne eq.symm).elim
      exact h _ n
    rcases mem_insert.mp mr with rfl|n
    · simpa only [dist,add_comm] using h q m
    exact far _ m _ n ne
  have b := top _ (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset hp (mem_powerset.mp sub)),big⟩)
  rw [card_insert_of_notMem miss] at b
  omega

def Close {X : Type*} [DecidableEq X] (x y : Finset X) (r : ℕ) :=
  (x \ y).card ≤ r ∧ (y \ x).card ≤ r

def volume (U : Finset V) (A : Finset (Sym2 V)) := min U.card (2*A.card)

theorem nets (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (nd : ∀ p ∈ P, p.Nodup) (comp : ∀ p ∈ P, ∀ q ∈ P, Compatible p q)
    (A : Finset (Sym2 V)) (t : ℕ) :
    ∃ N : Finset (Finset (Sym2 V)), N ⊆ P.image (active A) ∧
      N.card * t^2 ≤ (volume U A)^2 ∧
      ∀ x ∈ P.image (active A), ∃ y ∈ insert ∅ N, Close x y (4*t) := by
  obtain ⟨Q,inc,long,far,cover⟩ := maximal A P t
  have simple : ∀ p ∈ Q, p.Nodup := fun p hp => nd p (inc hp)
  have co : ∀ p ∈ Q, ∀ q ∈ Q, Compatible p q :=
    fun p hp q hq => comp p (inc hp) q (inc hq)
  have a := separated_bound U (fun p hp => sub p (inc hp)) simple co far long
  have b := (sparse_bound simple co far long).trans (Nat.pow_le_pow_left (tips_card A) 2)
  refine ⟨Q.image (active A),image_mono _ inc,(Nat.mul_le_mul_right _ card_image_le).trans ?_,?_⟩
  · unfold volume
    rcases le_total U.card (2*A.card) with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  by_cases size : 2*t ≤ (active A p).card
  · obtain ⟨q,hq,h⟩ := cover p hp size
    unfold dist at h
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem (active A) hq),by unfold Close; omega⟩
  exact ⟨∅,mem_insert_self _ _,by simp [Close]; omega⟩

end PathDiscrepancy.Packing
