import BodwinFlics.Arcs
import BodwinFlics.LiftedCycles

/-! §2.3. Realize each source path by placing all its heavy edges and
joining their endpoints by the direct shortest arcs in their clusters. -/
namespace BodwinFlics
open SimpleGraph LightSpanners
variable {n N k s : ℕ} (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s)
  (F : SimpleGraph (Fin n)) {u v : Fin n}

theorem join_ports (x a b : Fin n) :
    ∃ p : (assembly (chordsOf h ω F)).Walk (port h ω x a) (port h ω x b),
      p.IsPath ∧ (∀ z ∈ p.support, ∃ i : Fin (k*s), z = slot h x i) ∧
      p.edges.filter (· ∈ chordsOf h ω F) = [] ∧
      walkWeight (weights (chordsOf h ω F) s) p = gap (ω (x,a),ω (x,b)) := by
  unfold port
  obtain ⟨p,hp,hL,hsub⟩ := direct_arc h x (ω (x,a)) (ω (x,b))
  have hle : cycleGraph N ≤ assembly (chordsOf h ω F) := le_sup_left
  refine ⟨p.mapLe hle,hp.mapLe _,?_,?_,?_⟩
  · rw [Walk.support_mapLe_eq_support]
    exact hsub
  · rw [Walk.edges_mapLe_eq_edges]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hm,hc⟩ := List.mem_filter.mp he
    exact (valid_chords h ω F e (of_decide_eq_true hc)).2 (p.edges_subset_edgeSet hm)
  · rw [walkWeight_mapLe,walkWeight_eq_length_of_unit _ _ (fun e he =>
      sc_weight (valid_chords h ω F) _ (p.edges_subset_edgeSet he)),hL]

set_option maxHeartbeats 750000 in
theorem lift_path (q : F.Walk u v) (hp : q.IsPath) (a b : Fin n) :
    ∃ p : (assembly (chordsOf h ω F)).Walk (port h ω u a) (port h ω v b),
      p.IsPath ∧
      (∀ z ∈ p.support, ∃ x ∈ q.support, ∃ i : Fin (k*s), z = slot h x i) ∧
      p.edges.filter (· ∈ chordsOf h ω F) = q.edges.map (liftEdge h ω) ∧
      walkWeight (weights (chordsOf h ω F) s) p = steps ω q a b + (q.length:ℝ)*s := by
  induction q generalizing a with
  | @nil x =>
    obtain ⟨p,hp,hsub,hf,hw⟩ := join_ports h ω F x a b
    refine ⟨p,hp,fun z hz => ⟨x,by simp,hsub z hz⟩,hf,?_⟩
    simpa [steps,joins] using hw
  | @cons x y z e q ih =>
    obtain ⟨hp',hn⟩ := (Walk.cons_isPath_iff e q).mp hp
    obtain ⟨r,hr,hs,he,hcost⟩ := ih hp' x
    obtain ⟨l,hl,hlsub,hf,hw⟩ := join_ports h ω F x a y
    have hch : s(port h ω x y,port h ω y x) ∈ chordsOf h ω F :=
      (chord_iff h ω F).mpr ⟨x,y,e,rfl,rfl⟩
    refine ⟨l.append (.cons (liftAdj h ω e) r),?_,?_,?_,?_⟩
    · apply Walk.IsPath.mk'
      rw [Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append]
      refine ⟨hl.support_nodup, hr.support_nodup,?_⟩
      rintro i hi j hj rfl
      obtain ⟨a,rfl⟩ := hlsub i hi
      obtain ⟨t,ht,b,heq⟩ := hs _ hj
      exact hn ((slot_eq h heq).1.symm ▸ ht)
    · rw [Walk.support_append,Walk.support_cons,List.tail_cons,Walk.support_cons]
      intro i hi
      rcases List.mem_append.mp hi with hm|hm
      · exact ⟨x,by simp,hlsub i hm⟩
      · obtain ⟨t,ht,hmem⟩ := hs i hm
        exact ⟨t,List.mem_cons_of_mem _ ht,hmem⟩
    · rw [Walk.edges_append,List.filter_append,hf,List.nil_append]
      simp only [Walk.edges_cons,List.map_cons,List.filter_cons,hch,decide_true,ite_true,
        he,liftEdge_pair]
    · rw [walkWeight_append,walkWeight_cons,hw,hcost]
      rw [show weights (chordsOf h ω F) (s:ℝ) s(port h ω x y,port h ω y x) = s by
        simp [weights,hch]]
      simp only [steps,joins,List.map_cons,List.sum_cons,Walk.length_cons,
        Nat.cast_add,Nat.cast_one]
      ring

end BodwinFlics
