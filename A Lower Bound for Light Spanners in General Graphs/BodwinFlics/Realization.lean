import BodwinFlics.LiftPath
import BodwinFlics.Expected

/-! Lemma 13, exact event. A source cycle hits its gap budget exactly
when its projected edge sequence is realized by an actual short cycle.
The witness is built using the direct shortest arcs. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
  (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s)

noncomputable def realized (h : 4*(k*s)*n ≤ N) (e : F.Adj u v) (c : ℕ) (q : F.Walk v u) :
    Finset (Experiment n k s) :=
  univ.filter (fun ω => ∃ p ∈ liftedCycles h ω e c,
    p.edges.filter (· ∈ chordsOf h ω F) = q.edges.map (liftEdge h ω))

set_option maxHeartbeats 700000 in
theorem realized_eq (hs : 3 ≤ s) (hg : HighGirth F (2*k-1)) (e : F.Adj u v)
    (q : F.Walk v u) (hp : (Walk.cons e q).IsCycle)
    (hl : (Walk.cons e q).length = 2*k+2*c) :
    realized h e c q = shortJoins k c s q := by
  ext ω
  rw [realized,shortJoins,mem_filter,mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨p,hp',he⟩
    obtain ⟨_,hcy,hlen,hw⟩ := mem_filter.mp hp'
    obtain ⟨q',hf,hj⟩ := projection_of_complement h ω hs hg e p
      hcy.isTrail.edges_nodup hlen hw
    have hqq : q'.val = q := Walk.edges_injective
      (List.map_injective_iff.mpr (liftEdge_inj h ω) (hf.trans he))
    rw [hqq] at hj
    exact (mem_filter.mp hj).2
  · intro hbudget
    obtain ⟨hp',hn⟩ := (Walk.cons_isCycle_iff q e).mp hp
    obtain ⟨p,hp,_,hf,hw⟩ := lift_path h ω F q hp' u v
    have hcost : (s:ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ threshold k s*s := by
        rw [hw,threshold_mul k (by omega)]
        rw [Walk.length_cons] at hl
        have hh : s + (steps ω q u v + q.length*s) ≤ 2*k + 2*k*s := by
          have heq := congrArg (fun n => n*s) hl
          rw [add_mul,add_mul,one_mul] at heq
          omega
        exact_mod_cast hh
    refine ⟨p,mem_filter.mpr ⟨?_,?_,?_,?_⟩,hf⟩
    · exact mem_biUnion.mpr ⟨p.length,mem_range.mpr
        (Nat.lt_succ_of_le (short_length h ω hs p hcost)),mem_finsetWalkLength_iff.mpr rfl⟩
    · apply (Walk.cons_isCycle_iff _ _).mpr
      refine ⟨hp,fun hbad => hn ?_⟩
      have hch : liftEdge h ω s(u,v) ∈ chordsOf h ω F :=
        (chord_iff h ω F).mpr ⟨u,v,e,rfl,rfl⟩
      have hm : liftEdge h ω s(u,v) ∈ p.edges.filter (· ∈ chordsOf h ω F) :=
        List.mem_filter.mpr ⟨hbad,decide_eq_true hch⟩
      rw [hf] at hm
      obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
      exact (liftEdge_inj h ω heq) ▸ hd
    · rw [hf,List.length_map,Walk.length_edges]
      exact hl
    · exact hcost

theorem lemma13_realized (hk : 1 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (e : F.Adj u v) (q : F.Walk v u) (hp : (Walk.cons e q).IsCycle)
    (hl : (Walk.cons e q).length = 2*k+2*c) :
    (realized h e c q).card * ((2*k+2*c).factorial * s^(2*k+2*c)) ≤
      Fintype.card (Experiment n k s) * 8^(2*k+2*c) := by
  rw [realized_eq h hs hg e q hp hl]
  exact lemma13_cycle hk (by omega) e q hp hl

end BodwinFlics
