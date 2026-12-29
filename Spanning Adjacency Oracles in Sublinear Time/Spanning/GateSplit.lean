import Spanning.GateCount

namespace Spanning.Gates
open Finset
variable {V : Type} [DecidableEq V] {G H : Graph V} {S : Finset V} {o : V}

theorem avoid (fr : Fresh G o) {x : V} (h : x ≠ o) : ¬Reach G x o := by
  intro e
  have c := constant_on_walk (c := fun v => decide (v = o)) e (fun a ha => by
    simp [(fr _ ha).1,(fr _ ha).2])
  simp [h] at c

theorem mandatory (fr : Fresh G o) (out : o ∉ S) (sep : Separate G S)
    (ok : Spans (attach G o S) H) : star o S ⊆ H := by
  classical
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have h : Reach H a o := (ok.2 _ _).mp (Reach.edge
    (mem_union_right _ (mem_image_of_mem _ ha)))
  let c := fun v => decide (Reach G a v)
  have n : c a ≠ c o := by
    have u := avoid fr (show a ≠ o from fun e => out (e ▸ ha))
    simp [c,Reach.refl,u]
  obtain ⟨f,hf⟩ := must_cross h n
  obtain ⟨m,k⟩ := mem_filter.mp hf
  rcases mem_union.mp (ok.1 m) with g|g
  · have eq : Reach G a f.1 ↔ Reach G a f.2 :=
      ⟨fun p => p.trans (.edge g),fun p => p.trans (Reach.edge g).symm⟩
    exact (k (by simp [c,eq])).elim
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp g
    have u := avoid fr (show a ≠ o from fun e => out (e ▸ ha))
    have r : Reach G a b := by
      by_contra d
      exact k (by simp [c,d,u])
    rw [sep a ha b hb r]
    exact m

theorem restrict (fr : Fresh G o) (sep : Separate G S) (cov : Covers G o S)
    (ok : Spans (attach G o S) H) : Spans G (G ∩ H) := by
  classical
  apply spans_of_edges inter_subset_left
  intro e he
  let x := e.1
  obtain ⟨a,ha,ga⟩ := cov x (fr _ he).1
  let c := fun v => if Reach G x v then decide (Reach (G ∩ H) x v)
    else decide (Reach (G ∩ H) x a)
  have cons (f : V × V) (m : f ∈ H) : c f.1 = c f.2 := by
    rcases mem_union.mp (ok.1 m) with g|g
    · have r : Reach (G ∩ H) f.1 f.2 := .edge (mem_inter.mpr ⟨g,m⟩)
      have eq : Reach G x f.1 ↔ Reach G x f.2 :=
        ⟨fun p => p.trans (.edge g),fun p => p.trans (Reach.edge g).symm⟩
      have sub : Reach (G ∩ H) x f.1 ↔ Reach (G ∩ H) x f.2 :=
        ⟨fun p => p.trans r,fun p => p.trans r.symm⟩
      simp [c,eq,sub]
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp g
      have u := avoid fr (show x ≠ o from (fr _ he).1)
      by_cases h : Reach G x b
      · have k := sep a ha b hb (ga.symm.trans h)
        subst b
        simp [c,u]
      · simp [c,h,u]
  have path := (ok.2 _ _).mp (Reach.edge (mem_union_left (star o S) he))
  have a := constant_on_walk path cons
  have b : Reach G x e.2 := Reach.edge he
  change c x = c e.2 at a
  simpa [c,Reach.refl,b] using a

theorem decomposition (fr : Fresh G o) (out : o ∉ S) (sep : Separate G S)
    (cov : Covers G o S) :
    Spans (attach G o S) H ↔
      H ⊆ attach G o S ∧ star o S ⊆ H ∧ Spans G (G ∩ H) := by
  refine ⟨fun ok => ⟨ok.1,mandatory fr out sep ok,restrict fr sep cov ok⟩,?_⟩
  rintro ⟨a,b,c⟩
  apply spans_of_edges a
  intro e he
  rcases mem_union.mp he with m|m
  · exact ((c.2 _ _).mp (.edge m)).mono inter_subset_right
  · exact .edge (b m)

end Spanning.Gates
