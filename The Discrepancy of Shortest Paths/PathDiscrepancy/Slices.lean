import PathDiscrepancy.TableRMS

namespace PathDiscrepancy.Window
open Finset Ordered
variable {V I X R : Type*} [DecidableEq V]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {S : Finset V} {l : V → ℕ} {d D : ℕ} {row : I → Finset V}
variable {f : V → X} {G : Finset (X × X)} {level : X → ℕ} {w : X → X → R}

structure Placed (P : Finset I) (S : Finset V) (row : I → Finset V) (l : V → ℕ)
    (f : V → X) (G : Finset (X × X)) (level : X → ℕ) (w : X → X → R) : Prop where
  inj : Set.InjOn f S
  mono : ∀ x ∈ S, ∀ y ∈ S, l x < l y → level (f x) < level (f y)
  paths : ∀ i ∈ P, ∃ p, Geodesic (baseAdj G level) w p ∧
    p.Pairwise (fun x y => level x < level y) ∧ ∀ z ∈ S, f z ∈ p ↔ z ∈ row i

theorem Placed.slice (v : Placed P S row l f G level w)
    (h : LayeredInput P S row l (4*d) D) {i : I} (hi : i ∈ P)
    {e : V × V} (tag : e ∈ tags l d row i) :
    ∃ q, along G level q ∧ uniqueSimple (baseAdj G level) w (f e.1) (f e.2) q ∧
      ∀ z ∈ band l d d S, f z ∈ q ↔ z ∈ row i := by
  obtain ⟨p,g,inc,mem⟩ := v.paths i hi
  obtain ⟨x,y⟩ := e
  obtain ⟨mx,_,lx⟩ := mem_filter.mp (mem_product.mp tag).1
  obtain ⟨my,ly,_⟩ := mem_filter.mp (mem_product.mp tag).2
  change l x < 0+d at lx
  change 3*d ≤ l y at ly
  have sx := h.inside i hi mx
  have sy := h.inside i hi my
  have xy := v.mono x sx y sy (by omega)
  obtain ⟨q,hq,b⟩ := bracket ((mem x sx).mpr mx) ((mem y sy).mpr my)
  have chain := (inc.sublist hq.sublist).isChain
  have ends : Ends q (f x) (f y) := by
    rcases b with b|b
    · exact b
    rcases ordered_ends level (fun _ _ h => h) chain b with eq|lt
    · exact (xy.ne (congrArg level eq.symm)).elim
    exact (xy.asymm lt).elim
  have geo := g.infix hq
  refine ⟨q,chain_along geo.chain chain,⟨⟨ends.1,ends.2,geo.chain⟩,geo.simple,
    fun _ hr _ ne => geo.strict _ _ ends.1 ends.2 _ hr ne⟩,?_⟩
  intro z hz
  obtain ⟨sz,lo,up⟩ := mem_filter.mp hz
  exact (bracket_middle inc hq ends (v.mono x sx z sz (by omega))
    (v.mono z sz y sy (by omega))).trans (mem z sz)

end PathDiscrepancy.Window
