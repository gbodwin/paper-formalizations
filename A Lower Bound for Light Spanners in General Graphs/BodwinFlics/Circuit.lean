import BodwinFlics.CycleProjection
import BodwinFlics.EventBounds
import BodwinFlics.FixedProjection

/-! §2.3. Less than twice the girth leaves room for only one simple
cycle in a closed trail. The directed projection therefore works for
every c, not just c = 0. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}

theorem circuit_short (hg : HighGirth F (2*k-1)) (e : F.Adj u v)
    (q : F.Walk v u) (hq : (Walk.cons e q).IsCircuit)
    (hl : (Walk.cons e q).length < 4*k) : (Walk.cons e q).IsCycle := by
  apply (Walk.cons_isCycle_iff q e).mpr
  refine ⟨?_, (List.nodup_cons.mp hq.isTrail.edges_nodup).1⟩
  apply hq.isTrail.of_cons.isPath_iff_isSubwalk_imp_not_isCycle.mpr
  rintro x w ⟨l,r,rfl⟩ hw
  have htail : (Walk.cons e (l.append r)).IsCircuit := by
    refine ⟨⟨?_⟩,by simp⟩
    have hn := hq.isTrail.edges_nodup
    simp only [Walk.edges_cons,Walk.edges_append,List.nodup_cons,List.nodup_append,
      List.mem_append,not_or] at hn ⊢
    exact ⟨⟨hn.1.1.1,hn.1.2⟩,hn.2.1.1,hn.2.2.1,
      fun a ha b hb => hn.2.2.2 a (Or.inl ha) b hb⟩
  have h₁ := circuit_lower hg htail
  have h₂ := hg _ _ hw
  simp only [Walk.length_cons,Walk.length_append] at hl h₁
  omega

theorem threshold_cap (hs : 3 ≤ s) (k : ℕ) :
    threshold k s * s ≤ 3*↑(k*s) := by
  rw [threshold_mul k (by omega)]
  exact_mod_cast (show 2*k+2*k*s ≤ 3*(k*s) by
    nlinarith [Nat.mul_le_mul_left k (show 2 ≤ s by omega)])

variable (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s)

theorem projection_of_complement (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (e : F.Adj u v)
    (p : (assembly (chordsOf h ω F)).Walk (port h ω v u) (port h ω u v))
    (hp : (liftEdge h ω s(u,v) :: p.edges).Nodup)
    (hlen : (p.edges.filter (· ∈ chordsOf h ω F)).length+1 = 2*k+2*c)
    (hw : (s:ℝ) + walkWeight (weights (chordsOf h ω F) s) p ≤ threshold k s*s) :
    ∃ q : ↥(cyclesThrough e (2*k+2*c)),
      q.val.edges.map (liftEdge h ω) = p.edges.filter (· ∈ chordsOf h ω F) ∧
      ω ∈ shortJoins k c s q.val := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hb := hw.trans (threshold_cap hs k)
  obtain ⟨q,hq,hcost⟩ := project_walk h ω F hs' p rfl (u := v) (a := u) .nil
    (by rw [Walk.length_nil,Nat.cast_zero]; linarith)
  have he : liftEdge h ω s(u,v) ∈ chordsOf h ω F :=
    (chord_iff h ω F).mpr ⟨u,v,e,rfl,rfl⟩
  have ht : (Walk.cons e q).IsCircuit := by
    refine ⟨⟨List.Nodup.of_map (liftEdge h ω) ?_⟩,by simp⟩
    have hd := hp.filter (fun z => decide (z ∈ chordsOf h ω F))
    simpa only [List.filter_cons,he,decide_true,ite_true,Walk.edges_cons,
      List.map_cons,hq] using hd
  rw [← hq,List.length_map,Walk.length_edges] at hlen
  simp only [Walk.length_nil,Nat.cast_zero,zero_add] at hcost
  rw [threshold_mul k (by omega)] at hw
  have hcost' : steps ω q u v + (q.length+1)*s ≤ 2*k+2*k*s := by
    have hh : (steps ω q u v:ℝ) + ((q.length:ℝ)+1)*s ≤ ((2*k+2*k*s : ℕ):ℝ) := by
      linarith
    exact_mod_cast hh
  have hgap : 2*c*s + steps ω q u v ≤ 2*k := by
    rw [hlen,add_mul] at hcost'
    omega
  have hlen' : (Walk.cons e q).length < 4*k := by
    rw [Walk.length_cons,hlen]
    have hd := Nat.mul_le_mul_left (2*c) hs
    omega
  have hc := circuit_short hg e q ht hlen'
  exact ⟨⟨q,mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr (by omega),hc⟩⟩,hq,
    mem_filter.mpr ⟨mem_univ _,hgap⟩⟩

end BodwinFlics
