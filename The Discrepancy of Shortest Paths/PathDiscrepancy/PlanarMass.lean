import PathDiscrepancy.AttachSites
import PathDiscrepancy.SplitMass

namespace PathDiscrepancy.Grid
open Ordered Finset Window
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {loc : Node → Site C} {n k d : ℕ}

theorem Input.graph_mass (ext : RMS.LarsenSpectral.{0,0,_} R) (h : Input R 1048576 2 n)
    (eq : h.L = 4*d) (exp : h.k = k)
    (draw : placed h.ψ (nodes h.L h.m) loc) (sub : (nodes h.L h.m).image loc ⊆ K)
    (conn : ∀ u ∈ K, ∀ v ∈ K, Reach (compressed (lattice h.L h.m h.D) h.ψ K) u v) :
    splitMass R (links (lattice h.L h.m h.D) h.ψ K) (index K)
      (h.P.card*d^3) (4608*(16*(2+2)+2)^2) := by
  classical
  let E := lattice h.L h.m h.D
  let S := nodes h.L h.m
  let G := links E h.ψ K
  have len := h.len
  obtain ⟨i,hi⟩ := card_pos.mp h.pos
  have live : S.Nonempty := card_pos.mp
    ((show 0 < (rows h.L h.j h.f i).card by rw [h.layered.length i hi]; exact len).trans_le
      (card_le_card (h.layered.inside i hi)))
  obtain ⟨f,pl,inj,mono⟩ := draw.embed sub live
  obtain ⟨W,pos,paths⟩ := through (paths := walks h.L h.j h.f)
    draw sub h.layered.inside h.routes
  let w := fun x y : K => tariff W x.val y.val
  have val : Placed h.P S (rows h.L h.j h.f) Prod.fst f G (index K) w := by
    refine ⟨inj,mono,?_⟩
    intro j hj
    obtain ⟨q,g,inc,mem⟩ := paths j hj
    refine ⟨q,g,inc,fun z hz => ?_⟩
    rw [← show loc z ∈ q.map Subtype.val ↔ z ∈ rows h.L h.j h.f j from mem z hz,← pl z hz]
    constructor
    · exact fun h => List.mem_map_of_mem h
    intro m
    obtain ⟨u,hu,e⟩ := List.mem_map.mp m
    exact (Subtype.ext e : u = f z) ▸ hu
  have linked : ∀ x y, Reach (baseAdj G (index K)) x y := by
    intro u v
    exact Domain.reaches u v link_iff
      (fun x y e => ((suppression E h.ψ K 0).ends x y e).2) (conn _ u.property _ v.property)
  have layered : LayeredInput h.P S (rows h.L h.j h.f) Prod.fst (4*d) h.M := by
    rw [← eq]; exact h.layered
  exact split_mass ext layered k 2 (by rw [← eq,← exp]; exact h.size)
    (by unfold S; rw [count_nodes,← exp]; exact h.many)
    (by unfold S; rw [count_nodes,← eq]; exact h.degree)
    h.pos (by omega) val
    (fun x y a => tariff_positive E h.ψ K pos _ _ ((link_iff x y).mp a))
    (fun _ _ => tariff_symm W _ _) linked

end PathDiscrepancy.Grid
