import UniqueShortestPaths.Rigidity
import Mathlib.Data.Fintype.List

noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {V I : Type*}

theorem positive_witness [Fintype V] {P : I → Path V} (h : Strong P) :
    ∃ E w, Realizes P E w ∧ ∀ c : Path V, c.Walk E → c.target = c.source →
      1 < c.nodes.length → 0 < c.cost w := by
  obtain ⟨E,w,hw⟩ := h
  refine ⟨used P,w,fun i => ⟨⟨(hw i).1.1,fun _ h => ⟨i,h⟩⟩,?_⟩,?_⟩
  · exact fun q hq => (hw i).2 q ⟨hq.1,fun e he => hw.subset (hq.2 e he)⟩
  · intro c hc ht hn
    rw [Path.cost_flow]
    exact hw.cycle_pos hc ht hn

namespace Path

theorem nodes_ne_nil (p : Path V) : p.nodes ≠ [] := by cases p <;> simp [nodes]

theorem nodes_inj : Function.Injective (nodes (V := V)) := by
  intro p q
  induction p generalizing q with
  | last a =>
    cases q with
    | last b => simp [nodes]
    | step b q => simp [nodes, Ne.symm q.nodes_ne_nil]
  | step a p ih =>
    cases q with
    | last b => simp [nodes, p.nodes_ne_nil]
    | step b q =>
      intro h
      obtain ⟨rfl,hh⟩ := List.cons.inj h
      rw [ih hh]

instance finite_simple [Fintype V] : Finite {p : Path V // p.Simple} :=
  Finite.of_injective (fun p => (⟨p.val.nodes,p.property⟩ : {l : List V // l.Nodup}))
    (fun _ _ h => Subtype.ext (nodes_inj (congrArg Subtype.val h)))

instance finite_circuits [Fintype V] : Finite {p : Path V // p.Circuit} := by
  let g : V × {p : Path V // p.Simple} → Path V := fun z => step z.1 z.2.val
  have h : {c : Path V | c.Circuit} ⊆ Set.range g := by
    rintro c ⟨a,p,rfl,_,_,hs⟩
    exact ⟨(a,⟨p,hs⟩),rfl⟩
  exact (Set.finite_range g).subset h

theorem target_mem (p : Path V) : p.target ∈ p.nodes := by
  induction p with
  | last => simp [target,nodes]
  | step a p ih => exact List.mem_cons.mpr (.inr ih)

theorem flow_head {a : V} {p : Path V} (h : a ≠ p.source) :
    0 < (step a p).flow ⟨(a,p.source),h⟩ :=
  add_pos_of_pos_of_nonneg (by simp [edge_apply]) (p.nonneg _)

theorem uses_tail {a : V} {p : Path V} {f : Vector V} (hu : (step a p).Uses f) :
    p.Uses f := fun e he => hu e (add_pos_of_nonneg_of_pos (edge_nonneg a p.source e) he)

theorem flow_in {p : Path V} {e : Arc V} (h : 0 < p.flow e) : e.val.2 ∈ p.nodes := by
  induction p with
  | last => simp [flow] at h
  | step a p ih =>
    apply List.mem_cons.mpr
    right
    by_cases hh : e.val = (a,p.source)
    · rw [hh]
      exact p.source_mem
    exact ih (by simpa [flow,edge_apply,hh] using h)

/-- After traversing one edge, the walk cannot return to the head of a simple host path. -/
theorem tail_restrict {a b : V} {p q : Path V} (hp : a ∉ p.nodes)
    (hq : (step b q).Proper) (hu : (step b q).Uses (step a p).flow) :
    q.source ∈ p.nodes ∧ q.Uses p.flow := by
  have aux (x : V) (r : Path V) (hr : (step x r).Proper)
      (h : (step x r).Uses (step a p).flow) : r.source ∈ p.nodes := by
    have hh := h _ (flow_head hr.1)
    by_cases he : (x,r.source) = (a,p.source)
    · rw [(Prod.mk.inj he).2]
      exact p.source_mem
    exact flow_in (p := p) (e := ⟨(x,r.source),hr.1⟩) (by simpa [flow,edge_apply,he] using hh)
  have hs := aux b q hq hu
  refine ⟨hs,?_⟩
  have havoid (r : Path V) (hr : r.Proper) (hx : r.source ∈ p.nodes)
      (h : r.Uses (step a p).flow) : a ∉ r.nodes := by
    induction r with
    | last x => simpa [nodes] using (show a ≠ x from fun he => hp (he.symm ▸ hx))
    | step x r ih =>
      simp only [nodes,List.mem_cons,not_or]
      exact ⟨fun he => hp (he.symm ▸ hx),
        ih hr.2 (aux x r hr h) (uses_tail h)⟩
  intro e he
  have hn : e.val ≠ (a,p.source) := by
    intro h
    have hm := source_of_flow he
    rw [h] at hm
    exact havoid q hq.2 hs (uses_tail hu) hm
  simpa [flow,edge_apply,hn] using uses_tail hu e he

theorem eq_of_uses {p q : Path V} (hp : p.Simple) (hq : q.Proper)
    (hs : q.source = p.source) (ht : q.target = p.target) (hu : q.Uses p.flow) : q = p := by
  induction p generalizing q with
  | last a =>
    cases q with
    | last b => exact congrArg last hs
    | step b q => have hh := hu _ (flow_head hq.1); simp [flow] at hh
  | step a p ih =>
    obtain ⟨ha,hp'⟩ := List.nodup_cons.mp hp
    cases q with
    | last b =>
      have he : a = p.target := hs.symm.trans ht
      exact False.elim (ha (he.symm ▸ p.target_mem))
    | step b q =>
      change b = a at hs
      subst b
      have hnext : q.source = p.source := by
        by_contra hn
        let e : Arc V := ⟨(a,q.source),hq.1⟩
        have hh : 0 < p.flow e := by simpa [flow,edge_apply,e,hn] using hu e (flow_head hq.1)
        exact ha (source_of_flow hh)
      exact congrArg (step a) (ih hp' hq.2 hnext ht (tail_restrict ha hq hu).2)

theorem no_circuit {p c : Path V} (hp : p.Simple) (hc : c.Circuit) :
    ¬ c.Uses p.flow := by
  obtain ⟨x,q,rfl,hx,ht,hq⟩ := hc
  intro hu
  induction p with
  | last a => have hh := hu _ (flow_head hx); simp [flow] at hh
  | step a p ih =>
    obtain ⟨ha,hp'⟩ := List.nodup_cons.mp hp
    obtain ⟨hs,hr⟩ := tail_restrict ha (show (step x q).Proper from
      ⟨hx,simple_proper hq⟩) hu
    have hne : x ≠ a := by
      intro he
      cases q with
      | last y => exact hx ht.symm
      | step y q =>
        have hm : (step y q).target ∈ p.nodes := by
          clear hu ih hq hx ht he
          generalize h : step y q = r at *
          clear h
          induction r with
          | last => exact hs
          | step z r ih =>
            apply ih
            · by_cases hh : z = r.source
              · rw [← hh]; exact hs
              exact flow_in (hr _ (flow_head hh))
            · exact uses_tail hr
        exact ha ((ht.trans he) ▸ hm)
    apply ih hp'
    intro e h
    by_cases hh : e.val = (x,q.source)
    · have hn : e.val ≠ (a,p.source) := fun h' => hne (Prod.mk.inj (hh.symm.trans h')).1
      simpa [flow,edge_apply,hn] using hu e h
    exact hr e (by simpa [flow,edge_apply,hh] using h)

end Path
end UniqueShortestPaths
