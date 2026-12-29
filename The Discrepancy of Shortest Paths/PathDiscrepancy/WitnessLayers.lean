import PathDiscrepancy.FullLayers

/-! Claim 6.6 on the very same drawing with the suppression guarantee of Remark 6.4. -/
namespace PathDiscrepancy.Grid
open Finset Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {E : Finset Edge}
variable {p q r : Site C} {e f : Edge} {B D : Site C → Prop}

variable {U A n : ℕ}

theorem Input.all_layers (g : Input R U A n) {loc : Node → Site C}
    (draw : placed g.ψ (nodes g.L g.m) loc)
    (scope : ∀ x ∈ C, 0 ≤ x ∧ x ≤ ((g.L-1:ℕ):R)) (i : ℕ) (hi : i ∈ g.P) :
    ∃ s t p, route (expanded (lattice g.L g.m g.D) g.ψ) s t p ∧
      retain ((nodes g.L g.m).image loc) p = (walks g.L g.j g.f i).map loc ∧
      p.map level = List.range' 0 C.card := by
  obtain ⟨b,s,t,h⟩ := g.routes i hi
  have st : s = (0,g.j i) := Option.some.inj (h.1.symm.trans (walk_head _ _ _ _))
  have en : t.1 = g.L - 1 := by
    have k := walk_last (g.f i) 0 (g.j i) (g.L-1) h.2.1
    simpa using k
  have hs : s ∈ nodes g.L g.m := by
    have j := g.starts i hi
    rw [st]
    exact mem_nodes.mpr ⟨g.len,by dsimp; omega⟩
  have ht : t ∈ nodes g.L g.m := by
    apply step_inside hs h
    exact List.mem_toFinset.mpr (List.mem_of_getLast? h.2.1)
  have src : route (sourceStep ((nodes g.L g.m).image loc) (lattice g.L g.m g.D) g.ψ b)
      (loc s) (loc t) ((walks g.L g.j g.f i).map loc) := by
    refine ⟨?_,?_,(List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => draw.step e))⟩
    · rw [List.head?_map,h.1]; rfl
    · rw [List.getLast?_map,h.2.1]; rfl
  obtain ⟨p,hr,fr,_⟩ := (source_refines _ g.ψ b 0 draw.integral (B := fun _ => True)
    (fun _ _ => trivial)).walk (mem_image_of_mem _ hs) src
  have a := (favored_route hr).1
  have u : up level p := hr.2.2.imp (fun {_ _} e => next_level e.segment)
  refine ⟨_,_,p,a,fr,full_layers (strips C g.ψ (lattice g.L g.m g.D)).layers a u ?_⟩
  intro x hx
  have l : (loc s).1.val = (s.1:R) := congrArg (@Prod.fst R R) (draw _ hs)
  have r : (loc t).1.val = (t.1:R) := congrArg (@Prod.fst R R) (draw _ ht)
  rw [l,r,en,st]
  simpa using scope x hx

end PathDiscrepancy.Grid
