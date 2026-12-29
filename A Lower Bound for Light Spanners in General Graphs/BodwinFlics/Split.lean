import BodwinFlics.Buckets
import BodwinFlics.CycleProjection

/-! §2.1. Replace each vertex by balanced groups of its incident
edges. Projecting a cycle yields a nonempty closed trail, so splitting
does not create a cycle shorter than the original girth. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)

abbrev Parts (u : V) := Fin (replicas (Fintype.card (G.neighborSet u)) d)
abbrev Copies := Σ u : V, Parts G d u

noncomputable def tag {u v : V} (e : G.Adj u v) : Parts G d u :=
  groupIndex d (⟨v,e⟩ : G.neighborSet u)

def splitGraph : SimpleGraph (Copies G d) where
  Adj x y := ∃ e : G.Adj x.1 y.1, tag G d e = x.2 ∧ tag G d e.symm = y.2
  symm := ⟨by
    rintro x y ⟨h,hx,hy⟩
    exact ⟨h.symm,hy,hx⟩⟩
  loopless := ⟨by rintro x ⟨e,_,_⟩; exact e.ne rfl⟩

def forgetCopy : splitGraph G d →g G where
  toFun := Sigma.fst
  map_rel' := by rintro x y ⟨e,_,_⟩; exact e

omit [DecidableEq V] in
theorem forget_inj : Set.InjOn (Sym2.map (forgetCopy G d)) (↑(splitGraph G d).edgeFinset) := by
  intro x hx y hy
  have h₁ := mem_edgeFinset.mp hx
  have h₂ := mem_edgeFinset.mp hy
  clear hx hy
  revert h₁ h₂
  refine Sym2.inductionOn₂ x y ?_
  rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,l⟩ ⟨z,m⟩ hx hy h
  have h₁ : ∃ e : G.Adj a b, tag G d e = i ∧ tag G d e.symm = j := (mem_edgeSet _).mp hx
  have h₂ : ∃ e : G.Adj c z, tag G d e = l ∧ tag G d e.symm = m := (mem_edgeSet _).mp hy
  obtain ⟨e,rfl,rfl⟩ := h₁
  obtain ⟨e',rfl,rfl⟩ := h₂
  change s(a,b) = s(c,z) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

omit [DecidableEq V] in
theorem split_girth {r : ℕ} (hg : HighGirth G r) : HighGirth (splitGraph G d) r := by
  intro a p hp
  have ht : (p.map (forgetCopy G d)).IsTrail := by
    rw [Walk.isTrail_def,Walk.edges_map]
    apply hp.isTrail.edges_nodup.map_on
    intro x hx y hy
    exact forget_inj G d (mem_edgeFinset.mpr (p.edges_subset_edgeSet hx))
        (mem_edgeFinset.mpr (p.edges_subset_edgeSet hy))
  have hc : (p.map (forgetCopy G d)).IsCircuit := by
    refine ⟨ht,fun hn => ?_⟩
    have h := congrArg Walk.length hn
    rw [Walk.length_map,Walk.length_nil] at h
    have := hp.three_le_length
    omega
  have hh := hg _ _ hc.isCycle_cycleBypass
  have hle := (p.map (forgetCopy G d)).length_cycleBypass_le_length
  rw [Walk.length_map] at hle
  exact hh.trans_le hle

theorem split_edge_count :
    (splitGraph G d).edgeFinset.card = G.edgeFinset.card := by
  let f := Sym2.map (forgetCopy G d)
  have he : (splitGraph G d).edgeFinset.image f = G.edgeFinset := by
    ext t
    refine Sym2.inductionOn t ?_
    intro u v
    constructor
    · intro h
      obtain ⟨z,hz,heq⟩ := mem_image.mp h
      rw [← heq]
      apply mem_edgeFinset.mpr
      revert hz
      refine Sym2.inductionOn z ?_
      intro x y hxy
      exact (mem_edgeSet G).mpr ((forgetCopy G d).map_rel
        ((mem_edgeSet _).mp (mem_edgeFinset.mp hxy)))
    · intro h
      have e := (mem_edgeSet G).mp (mem_edgeFinset.mp h)
      let x : Copies G d := ⟨u,tag G d e⟩
      let y : Copies G d := ⟨v,tag G d e.symm⟩
      exact mem_image.mpr ⟨s(x,y),mem_edgeFinset.mpr ((mem_edgeSet _).mpr
        ⟨e,rfl,rfl⟩),rfl⟩
  rw [← he,card_image_of_injOn (forget_inj G d)]

noncomputable def neighborEquiv (u : V) (i : Parts G d u) :
    (splitGraph G d).neighborSet ⟨u,i⟩ ≃
      {v : G.neighborSet u // groupIndex d v = i} where
  toFun y := by
    have he := ((splitGraph G d).mem_neighborSet _ _).mp y.property
    exact ⟨⟨y.val.1,he.choose⟩,he.choose_spec.1⟩
  invFun v := by
    have e : G.Adj u v.val.val := v.val.property
    exact ⟨⟨v.val.val,tag G d e.symm⟩,e,v.property,rfl⟩
  left_inv := by
    rintro ⟨⟨v,j⟩,h⟩
    obtain ⟨e,he,hj⟩ := ((splitGraph G d).mem_neighborSet _ _).mp h
    change tag G d e.symm = j at hj
    apply Subtype.ext
    exact congrArg (Sigma.mk v) hj
  right_inv := by intro v; rfl

omit [DecidableEq V] in
theorem split_degree {a : ℕ} (hd : 0 < d) (ha : 2*a ≤ d)
    (hmin : ∀ u, a ≤ G.degree u) (x : Copies G d) :
    a ≤ (splitGraph G d).degree x ∧ (splitGraph G d).degree x ≤ d := by
  obtain ⟨u,i⟩ := x
  rw [← card_neighborSet_eq_degree,Fintype.card_congr (neighborEquiv G d u i)]
  exact ⟨group_lower (by rw [card_neighborSet_eq_degree]; exact hmin _) ha i, group_upper hd i⟩

end BodwinFlics
