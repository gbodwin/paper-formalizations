import ExactGrid

namespace PathDiscrepancy.Grid.Dyadic.Net
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R}

/-- Symmetric, positive edge prices on the stated finite support. -/
def weighted (E : Finset Edge) (ψ : ℕ → R) (S : Finset (Site C)) (W : R) :=
  ∀ u v, compressed E ψ S u v →
    u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ compressed E ψ S v u ∧
    0 < tariff W u v ∧ tariff W u v = tariff W v u

theorem priced (E : Finset Edge) (ψ : ℕ → R) (S : Finset (Site C)) {W : R} (h : 0 < W) :
    weighted E ψ S W := by
  have ends : ∀ u v, segment E ψ (· ∈ S) u v → u ∈ S ∧ v ∈ S ∧ u ≠ v := by
    rintro u v ⟨e,_,span,hu,hv,m,n,_⟩
    refine ⟨hu.symm ▸ m,hv.symm ▸ n,?_⟩
    intro eq
    subst v
    exact (lt_irrefl _) span.2.1
  intro u v p
  have mem : u ∈ S ∧ v ∈ S ∧ u ≠ v := by
    rcases p with a|a
    · exact ends u v a
    obtain ⟨x,y,z⟩ := ends v u a
    exact ⟨y,x,Ne.symm z⟩
  exact ⟨mem.1,mem.2.1,mem.2.2,Or.symm p,tariff_positive E ψ S h u v p,tariff_symm W u v⟩

/-- Lemma 6.10 with the two path sets given directly, for unbounded n = 2^b.
The smaller family is exactly the image by restriction to the original sites. -/
theorem paper (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (m : ℕ) :
    ∃ (n b : ℕ) (C : Finset R) (E : Finset Edge) (ψ : ℕ → R) (W : R)
      (S K : Finset (Site C)) (Q : Finset (List (Site C))),
      m ≤ n ∧ n = 2^b ∧ S.card = n ∧ S ⊆ K ∧ K.card = n*(3*(1048576+1)^3*b^6) ∧
      weighted E ψ S W ∧ weighted E ψ K W ∧ Plane E ψ K ∧
      Q.card = n*b ∧ (Q.image (retain S)).card = n*b ∧
      ∀ q ∈ Q, q.toFinset ⊆ K ∧ (retain S q).toFinset ⊆ S ∧ ∃ s t,
        uniqueSimple (compressed E ψ K) (tariff W) s t q ∧
        uniqueSimple (compressed E ψ S) (tariff W) s t (retain S q) := by
  obtain ⟨k,b,lb,eq,⟨h⟩⟩ := six_ten (dyadic R) m
  let S := (nodes h.h.L h.h.m).image h.loc
  refine ⟨total k,b,h.C,lattice h.h.L h.h.m h.h.D,h.h.ψ,h.W,S,h.K,h.P.image h.Q,
    lb,eq,h.base,h.sub,h.size,priced _ _ _ h.pos,priced _ _ _ h.pos,h.planar,h.new_count,?_,?_⟩
  · rw [image_image]
    apply Eq.trans _ h.old_count
    apply congrArg Finset.card
    apply image_congr
    intro i hi
    obtain ⟨_,_,_,_,r,_⟩ := h.paths i hi
    exact r
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨s,t,old,new,r,sub⟩ := h.paths i hi
    refine ⟨sub,?_,s,t,new,?_⟩
    · rw [retain_toFinset]; exact inter_subset_left
    · exact r.symm ▸ old

#print axioms paper
end PathDiscrepancy.Grid.Dyadic.Net
