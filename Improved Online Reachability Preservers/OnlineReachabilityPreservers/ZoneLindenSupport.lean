import OnlineReachabilityPreservers.ZoneLindenCost

/-! Discard empty labels before charging the two mixed rectangles. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

variable {I V : Type*} [Fintype I]

theorem included {X : I → Finset V} {S : Finset I} (off : ∀ i, i ∉ S → X i = ∅)
    (D : ℕ) : heavy X D ⊆ S := by
  intro i m
  by_contra miss
  have big := (mem_filter.mp m).2
  rw [off i miss,card_empty] at big
  omega

theorem split [DecidableEq V] {X : I → Finset V} {S : Finset V} (D : ℕ) (part : ∀ i, X i ⊆ S)
    (A : Finset V) :
    bulk X D = (∑ i ∈ heavy X D, (X i ∩ A).card) +
      (∑ i ∈ heavy X D, (X i ∩ (S \ A)).card) := by
  rw [bulk,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have eq : X i ∩ (S \ A) = X i \ A := by
    ext v
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,part i h.1,h.2⟩⟩
  rw [eq,card_inter_add_card_sdiff]

theorem On.v (s : On rows C B) (i) : SharedBins.marks rows i ⊆ C := by
  intro v m
  by_contra miss
  have a : i ∈ hits rows v := mem_occurrences.mpr m
  rw [s.off v miss] at a
  simp at a

theorem On.i (s : On rows C B) (v) : hits rows v ⊆ B := by
  intro i m
  by_contra miss
  have a : v ∈ SharedBins.marks rows i := mem_occurrences.mp m
  rw [s.none i miss] at a
  simp at a

theorem ceiling {X : I → Finset V} {D : ℕ} (cap : ∀ i, (X i).card ≤ t*D) :
    bulk X D ≤ t*(D*(heavy X D).card) := by
  have bound := sum_le_sum (s:=heavy X D) fun i _ => cap i
  rw [sum_const,smul_eq_mul] at bound
  exact bound.trans_eq (by ring)

end OnlineReachabilityPreservers.Linden
