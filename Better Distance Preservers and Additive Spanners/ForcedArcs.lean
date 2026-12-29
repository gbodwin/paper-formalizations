import Retie
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Arcs V}
    {S : Finset V} {d : ℕ} {π ρ : Scheme G}

theorem same_orientation {p : V × V} {i j : ℕ} (hi : i < (π p).n) (hj : j < (ρ p).n)
    (eq : s((π p).w.atV i,(π p).w.atV (i+1)) = s((ρ p).w.atV j,(ρ p).w.atV (j+1))) :
    ((π p).w.atV i,(π p).w.atV (i+1)) = ((ρ p).w.atV j,(ρ p).w.atV (j+1)) := by
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext a b
  have l := (π p).w.prefixShort (Subset.refl _) (π p).sh (i := i+1) hi
  have r := (ρ p).w.prefixShort (Subset.refl _) (ρ p).sh (i := j+1) hj
  rw [b] at l
  rw [← a] at r
  have := l ((ρ p).w.pre j hj.le)
  have := r ((π p).w.pre i hi.le)
  omega

def Forced (π : Scheme G) (P : Arcs V) (e : V × V) :=
  ∃ p ∈ P, ∀ ρ : Scheme G, overlay ρ P ⊆ overlay π P → uses ρ p e

theorem Minimum.force_orientation (m : Minimum π P) {e : Sym2 V} (he : e ∈ overlay π P) :
    ∃ u v, e = s(u,v) ∧ Forced π P (u,v) := by
  obtain ⟨H,eq,le,_⟩ := overlay_preserves π P
  obtain ⟨p,hp,required⟩ := m.essential eq le (eq.symm ▸ he)
  have all (ρ : Scheme G) (sub : overlay ρ P ⊆ overlay π P) :
      ∃ j < (ρ p).n, s((ρ p).w.atV j,(ρ p).w.atV (j+1)) = e := by
    rw [← eq] at sub
    exact required ⟨(ρ p).n,⟨(ρ p).w.atV,(ρ p).w.first,(ρ p).w.last,
      fun i hi => mem_arcs.mpr (H.mem_edgeSet.mp (sub ⟨p,hp,i,hi,rfl⟩))⟩,(ρ p).sh⟩
  obtain ⟨i,hi,first⟩ := all π (Set.Subset.refl _)
  refine ⟨_,_,first.symm,p,hp,?_⟩
  intro ρ sub
  obtain ⟨j,hj,last⟩ := all ρ sub
  exact ⟨j,hj,same_orientation hj hi (last.trans first.symm)⟩

noncomputable def necessary (π : Scheme G) (P : Arcs V) : Arcs V := by
  classical
  exact univ.filter (Forced π P)

theorem necessary_sub (sub : overlay ρ P ⊆ overlay π P) : necessary π P ⊆ directed ρ P := by
  classical
  intro e he
  obtain ⟨p,hp,force⟩ := (mem_filter.mp he).2
  exact (mem ρ P).mpr ⟨p,hp,force ρ sub⟩

theorem necessary_size (m : Minimum π P) : (overlay π P).ncard ≤ (necessary π P).card := by
  classical
  have sub : overlay π P ⊆ (fun e : V × V => s(e.1,e.2)) '' (necessary π P : Set _) := by
    intro e he
    obtain ⟨u,v,eq,h⟩ := m.force_orientation he
    exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h⟩,eq.symm⟩
  simpa using (Set.ncard_le_ncard sub).trans Set.ncard_image_le

/-- Every forced orientation can be counted simultaneously. In particular
any choice of one such orientation per edge has this bound. -/
theorem forced_collisions [DecidableEq V] (m : Minimum π P)
    (src : Sources P S) (hd : Diameter (arcs G) S d) (A : Arcs V) (sub : A ⊆ necessary π P) :
    ((A ×ˢ A).filter (fun z => z.1.2 = z.2.2 ∧ z.1 ≠ z.2)).card ≤
      P.card * (S.card * (2*d+1)) := by
  obtain ⟨ρ,eq,_,_,_,bound,_⟩ := retie m src hd
  have a := Subset.trans sub (necessary_sub eq.subset)
  rw [count] at bound
  exact (card_le_card (filter_subset_filter _ (product_subset_product a a))).trans bound
end Better.Branch
