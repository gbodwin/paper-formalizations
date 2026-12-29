import BodwinFlics.Clusters
import BodwinFlics.Pruning
/-! §2.2. Simultaneous endpoint choice and expansion of a simple
n-vertex graph. Extra, unused coordinates keep the sample space a product. -/
namespace BodwinFlics
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {n N B : ℕ} (h : 4*B*n ≤ N) (ω : Fin n × Fin n → Fin B)

def port (u v : Fin n) : Fin N := slot h u (ω (u,v))

def liftEdge : Sym2 (Fin n) → Sym2 (Fin N) :=
  Sym2.lift ⟨fun u v => s(port h ω u v, port h ω v u),fun _ _ => Sym2.eq_swap⟩

theorem liftEdge_pair (u v : Fin n) :
    liftEdge h ω s(u,v) = s(port h ω u v,port h ω v u) := rfl

theorem port_vertex {u v a b : Fin n} (he : port h ω u v = port h ω a b) :
    u = a := (slot_eq h he).1

theorem liftEdge_inj : Function.Injective (liftEdge h ω) := by
  intro x y
  refine Sym2.inductionOn₂ x y ?_
  intro u v a b he
  rw [liftEdge_pair, liftEdge_pair, Sym2.eq_iff] at he
  rw [Sym2.eq_iff]
  exact he.imp (fun hh => ⟨port_vertex h ω hh.1,port_vertex h ω hh.2⟩)
    (fun hh => ⟨port_vertex h ω hh.1,port_vertex h ω hh.2⟩)

noncomputable def chordsOf (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin N)) :=
  G.edgeFinset.image (liftEdge h ω)

theorem chords_card (G : SimpleGraph (Fin n)) :
    (chordsOf h ω G).card = G.edgeFinset.card :=
  card_image_of_injective _ (liftEdge_inj h ω)

theorem chord_iff (G : SimpleGraph (Fin n)) {x y : Fin N} :
    s(x,y) ∈ chordsOf h ω G ↔
      ∃ u v, G.Adj u v ∧ x = port h ω u v ∧ y = port h ω v u := by
  constructor
  · intro hmem
    obtain ⟨e,he,hl⟩ := mem_image.mp hmem
    revert he hl
    refine Sym2.inductionOn e ?_
    intro u v hu hv
    have ha : G.Adj u v := (mem_edgeSet G).mp (mem_edgeFinset.mp hu)
    rw [liftEdge_pair,Sym2.eq_iff] at hv
    rcases hv with hh|hh
    · exact ⟨u,v,ha,hh.1.symm,hh.2.symm⟩
    · exact ⟨v,u,ha.symm,hh.2.symm,hh.1.symm⟩
  · rintro ⟨u,v,hu,rfl,rfl⟩
    exact mem_image.mpr ⟨s(u,v),mem_edgeFinset.mpr ((mem_edgeSet G).mpr hu),rfl⟩

theorem valid_chords (G : SimpleGraph (Fin n)) : Chords (chordsOf h ω G) := by
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  obtain ⟨u,v,hu,rfl,rfl⟩ := (chord_iff h ω G).mp he
  refine ⟨fun hd => hu.ne (port_vertex h ω (Sym2.mk_isDiag_iff.mp hd)),?_⟩
  exact fun hsc => distinct_chord h hu.ne _ _ ((mem_edgeSet _).mp hsc)

theorem expanded_adjacency (G : SimpleGraph (Fin n)) {x y : Fin N} :
    (assembly (chordsOf h ω G)).Adj x y ↔ (cycleGraph N).Adj x y ∨
      ∃ u v, G.Adj u v ∧ x = port h ω u v ∧ y = port h ω v u := by
  rw [← chord_iff h ω G, ← mem_edgeSet, assembly, edgeSet_sup, Set.mem_union, mem_edgeSet,
    LightSpanners.mem_edgeGraph]
  exact or_congr Iff.rfl ⟨And.left,fun he => ⟨he,(valid_chords h ω G _ he).1⟩⟩

end BodwinFlics
