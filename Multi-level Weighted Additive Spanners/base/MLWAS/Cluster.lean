import MLWAS.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


def nbr (G : Graph V) (U : Finset V) (a : V) := U.filter fun b => s(a,b) ∈ G.E

def stars (G : Graph V) (X U : Finset V) :=
  X.biUnion fun a => (nbr G U a).image fun b => s(a,b)

theorem stars_sub {X : Finset V} : stars G X U ⊆ G.E := by
  intro e he
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact (mem_filter.mp hb).2

theorem in_stars {X : Finset V} (a : x ∈ X) (b : y ∈ U) (e : s(x,y) ∈ G.E) :
    s(x,y) ∈ stars G X U :=
  mem_biUnion.mpr ⟨x,a,mem_image.mpr ⟨y,mem_filter.mpr ⟨b,e⟩,rfl⟩⟩

theorem stars_card {X : Finset V} (h : ∀ a ∈ X, (nbr G U a).card ≤ t) :
    (stars G X U).card ≤ X.card * t := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := X) (f := fun a => ((nbr G U a).image fun b => s(a,b)).card)
    (g := fun _ => t) fun a ha => card_image_le.trans (h a ha)

variable [Fintype V]

/-- A complete run of the clustering loop, with arbitrary eligible choices. -/
inductive Phase (G : Graph V) (t : ℕ) : Finset V → Family V → Edges V → Prop
  | stop (U : Finset V) (h : ∀ a, (nbr G U a).card < t) :
    Phase G t U ∅ (stars G univ U)
  | step {U C : Finset V} {A : Family V} {H : Edges V} (a : V) (h : C ⊆ nbr G U a) (hc : C.card = t)
    (rest : Phase G t (U \ C) A H) :
    Phase G t U (insert C A) (stars G (insert a C) C ∪ H)

theorem cluster (G : Graph V) (U : Finset V) (ht : 0 < t) : ∃ A H, Phase G t U A H := by
  by_cases h : ∀ a, (nbr G U a).card < t
  · exact ⟨_,_,.stop U h⟩
  push Not at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq ha
  have hsub := hC.trans (filter_subset _ _)
  have lt : (U \ C).card < U.card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨A,H,r⟩ := cluster G (U \ C) ht
  exact ⟨_,_,.step a hC hc r⟩
termination_by U.card

theorem Phase.count (p : Phase G t U A H) :
    A.card * t ≤ U.card ∧ H.card ≤ Fintype.card V * t + U.card * (t+1) := by
  induction p with
  | stop U h =>
    have e := stars_card (X := univ) fun a _ => (h a).le
    simp only [card_univ] at e
    exact ⟨by simp, e.trans (Nat.le_add_right ..)⟩
  | @step U C A H a h hc _ ih =>
    have e := card_sdiff_add_card_eq_card (h.trans (filter_subset _ _))
    have f := card_insert_le C A
    have g := card_insert_le a C
    have b : (stars G (insert a C) C).card ≤ (t+1) * t := by
      apply (stars_card (t := t) (fun _ _ => (card_filter_le ..).trans hc.le)).trans
      exact Nat.mul_le_mul_right _ (by omega)
    constructor
    · apply (Nat.mul_le_mul_right t f).trans
      rw [Nat.add_mul, one_mul]
      omega
    · apply (card_union_le ..).trans
      rw [← e,hc]
      nlinarith [ih.2]

omit [Fintype V] in
theorem Diameter.mono (h : Diameter G H C) (sub : H ⊆ K) : Diameter G K C := by
  intro a ha b hb
  obtain ⟨k,r,l⟩ := h a ha b hb
  exact ⟨k,r.mono sub,l⟩

theorem Phase.valid (p : Phase G t U A H) :
    H ⊆ G.E ∧ (∀ C ∈ A, Diameter G H C) ∧
      (∀ a ∈ U, ∀ b, s(a,b) ∈ G.E → s(a,b) ∉ H → ∃ C ∈ A, a ∈ C) := by
  induction p with
  | stop U h =>
    refine ⟨stars_sub,by simp,?_⟩
    intro a ha b hab hn
    apply False.elim ∘ hn
    rw [Sym2.eq_swap] at hab ⊢
    exact in_stars (mem_univ _) ha hab
  | @step U C A H a h hc _ ih =>
    refine ⟨union_subset stars_sub ih.1,?_,?_⟩
    · intro D hD
      rcases mem_insert.mp hD with rfl | hd
      · intro b hb c hc
        have spokes : ∀ u ∈ D, s(a,u) ∈ stars G (insert a D) D ∪ H := fun u hu =>
          mem_union_left _ (in_stars (mem_insert_self ..) hu (mem_filter.mp (h hu)).2)
        exact ⟨_, (Walk.edge (G := G) (spokes b hb)).rev.append (.edge (spokes c hc)),
          by have := (G.bounds _ (mem_filter.mp (h hb)).2).2
             have := (G.bounds _ (mem_filter.mp (h hc)).2).2
             omega⟩
      · exact (ih.2.1 _ hd).mono subset_union_right
    · intro b hb c e hn
      by_cases f : b ∈ C
      · exact ⟨_,mem_insert_self ..,f⟩
      obtain ⟨D,hd,hb'⟩ := ih.2.2 b (mem_sdiff.mpr ⟨hb,f⟩) c e (fun k => hn (mem_union_right _ k))
      exact ⟨D,mem_insert_of_mem hd,hb'⟩

end
end MLWAS
