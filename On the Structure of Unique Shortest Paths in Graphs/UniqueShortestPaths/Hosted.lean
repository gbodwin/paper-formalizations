import UniqueShortestPaths.Certificates
import UniqueShortestPaths.Segments

/-! Lemma 3.10 including the opening nonsimple case.
The author confirmed that graph-hosted words have no adjacent
repetitions. This does not rule out longer closed subwalks. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I]

namespace Path

omit [Fintype V] in
theorem prefix_bound {p q : Path V} (h : p.nodes <+: q.nodes) :
    p.source = q.source ∧ p.flow ≤ q.flow := by
  obtain ⟨l,rfl'⟩ := h
  induction p generalizing q with
  | last a =>
    refine ⟨?_,q.nonneg⟩
    cases q <;> simp [nodes] at rfl' <;> exact rfl'.1
  | step a p ih =>
    cases q with
    | last => simp [nodes,p.nodes_ne_nil] at rfl'
    | step b q =>
      obtain ⟨rfl,hq⟩ := List.cons.inj rfl'
      obtain ⟨hs,hf⟩ := ih hq
      refine ⟨rfl,?_⟩
      rw [flow,flow,hs]
      exact add_le_add le_rfl hf

theorem removable {p : Path V} (hp : p.Proper) (hn : ¬ p.Simple) :
    ∃ f : Vector V, 0 ≤ f ∧ f ≤ p.flow ∧ incidence f = 0 ∧ f ≠ 0 := by
  induction p with
  | last a => simp [Simple,nodes] at hn
  | step a p ih =>
    by_cases ha : a ∈ p.nodes
    · obtain ⟨l,r,he⟩ := List.append_of_mem ha
      have pre : (ending a l).nodes <+: p.nodes :=
        ⟨r,by simp [(ending_spec a l).1,he]⟩
      obtain ⟨hs,hf⟩ := prefix_bound pre
      let c := step a (ending a l)
      refine ⟨c.flow,c.nonneg,?_,?_,?_⟩
      · simp only [c,flow,hs]
        exact add_le_add le_rfl hf
      · rw [incidence_flow,show c.target = c.source from (ending_spec a l).2,sub_self]
      · have he' : a ≠ (ending a l).source := by rw [hs]; exact hp.1
        intro eq
        have h := flow_head he'
        change c.flow = 0 at eq
        change 0 < c.flow _ at h
        simp [eq] at h
    obtain ⟨f,hf,hl,hb,hd⟩ := ih hp.2 (fun h => hn (List.nodup_cons.mpr ⟨ha,h⟩))
    exact ⟨f,hf,hl.trans (le_add_of_nonneg_left (edge_nonneg _ _)),hb,hd⟩

end Path

theorem hosted_not_rigid {P : I → Path V} (i j : I) (hne : i ≠ j)
    (hp : (P i).Proper) (hn : ¬ (P i).Simple) : ¬ Rigid (multiflow P) := by
  obtain ⟨f,hf,hb,hz,hd⟩ := Path.removable hp hn
  let G := fun k => multiflow P k - (if i = k then f else 0) + (if j = k then f else 0)
  have hr : Rival (multiflow P) G := by
    refine ⟨fun k => ?_,fun k => ?_,?_⟩
    · by_cases e : i = k
      · subst k
        simpa [G,hne.symm,multiflow] using sub_nonneg.mpr hb
      have hh : 0 ≤ if j = k then f else (0 : Vector V) := by split <;> simp [hf]
      simpa [G,e,multiflow] using add_nonneg (P k).nonneg hh
    · simp only [G,map_add,map_sub]
      split_ifs <;> simp [hz]
    simp [G,sum_add_distrib,sum_sub_distrib]
  intro h
  have eq := congrFun (h G hr) i
  simp [G,hne.symm] at eq
  exact hd (by simpa using eq)

theorem lemma_3_10 {P : I → Path V} (hp : ∀ i, (P i).Proper) (hk : 2 ≤ Fintype.card I)
    (h : Certificate (matrix P)) : ¬ Rigid (multiflow P) := by
  have ht : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hk
  by_cases hs : ∀ i, (P i).Simple
  · exact certificate_not_rigid (Classical.arbitrary I) hs h
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := exists_ne i
  exact hosted_not_rigid i j hj.symm (hp i) hi

end UniqueShortestPaths
