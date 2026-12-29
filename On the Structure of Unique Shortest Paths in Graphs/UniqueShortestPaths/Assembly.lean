import UniqueShortestPaths.SewnTest

/-! Realization on the actual corner quotient, with no unused vertices. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Simplify
open scoped Classical
universe u v t
variable {V : Type v} {I : Type u} {P Q : I → Path V}

theorem used (g : Gluing V) (x : g.Vertices) : ∃ i, x ∈ (g.colorful i).nodes := by
  have aux (s : Corner g.P) : ∃ i, g.pairing.left s ∈ (g.colorful i).nodes := by
    refine ⟨s.1,?_⟩
    rw [Gluing.colorful,readFaces,Path.tabulate_nodes,List.mem_ofFn]
    exact ⟨s.2,rfl⟩
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rcases s with c|d
  · exact aux c
  change ∃ i, g.pairing.vertex (.inr d) ∈ (g.colorful i).nodes
  rw [g.pairing.vertex_turn]
  exact aux (g.pairing.inMap.symm d)

theorem linked (g : Gluing V) : g.pairing.lifted.Connected := by
  intro A ha
  apply g.connected A
  intro d
  have hh := ha (readSides g.P g.pairing.left d)
  simp only [Pairing.lifted,Equiv.trans_apply,Equiv.symm_apply_apply] at hh
  exact hh

theorem realize [Fintype I] [Nonempty I] (m : Pairing P Q)
    (hp : ∀ i, (P i).Simple ∧ 3 ≤ (P i).nodes.length)
    (hq : ∀ i, (Q i).Simple ∧ 3 ≤ (Q i).nodes.length)
    (h : Clean (spine P) (partner m)) :
    ∃ (n : ℕ) (_ : NeZero n) (g : Gluing.{u,v} (V × Fin n)) (y : g.Vertices → Fin n)
      (f : g.Vertices → V) (idx : g.Faces → I), Isolated g.pairing.lifted y ∧
      (∀ i, (g.colorful i).relabel f = P (idx i)) ∧
      (∀ i, (g.gray i).relabel f = Q (idx i)) := by
  have hp' := step_out (P := P) fun i => (hp i).2
  have hq' := step_out (P := Q) fun i => (hq i).2
  obtain ⟨w,n,inst,he,hpos,hx,hb,ht⟩ := ready m h hp' hq'
  let c := Sheets.liftPair (n := n) m w he
  obtain ⟨A,ha,hn,hc⟩ := c.component
  let g : Gluing.{u,v} (V × Fin n) := ⟨A,inferInstance,hn.to_subtype,Mixed.family w A,
    Mixed.family (w ∘ m.matchSide.symm) A,c.restrict A ha,hc⟩
  let t := make m he ha
  exact ⟨n,inst,g,t.y,t.x,t.idx,isolate t (fun i => (hp i).1) (fun i => (hq i).1)
    hb ht h hp' he hx hpos,t.left,t.right⟩

variable {J : Type t} {S : J → Path V}

/-- Both face families are simple and long on the quotient. Its
ordinary colorful sides are unique even modulo reversal. -/
theorem assemble [Fintype V] [Fintype J] (hs : ∀ j, (S j).Simple) (hc : Consistent S)
    (hl : ∀ j, 3 ≤ (S j).nodes.length) (hn : ¬ Strong S) :
    ∃ (n : ℕ) (_ : NeZero n) (W : Type v) (g : Gluing.{max t v,v} W)
      (y : g.Vertices → Fin n) (f : g.Vertices → V), Isolated g.pairing.lifted y ∧
      (∀ i, (g.colorful i).relabel f ∈ Set.range S) ∧
      (∀ i, (g.gray i).relabel f ∉ Set.range S) ∧
      (∀ i, (g.colorful i).Simple ∧ 3 ≤ (g.colorful i).nodes.length) ∧
      (∀ i, (g.gray i).Simple ∧ 3 ≤ (g.gray i).nodes.length) := by
  obtain ⟨K,ik,hk,W,iw,a,hir⟩ := prepare hs hc hl hn
  obtain ⟨p,z,hp,h⟩ := clean_pair a.b hir (fun i => (a.color i).2) (fun i => (a.gray i).2)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n,inst,g,y,f,idx,hb,hc,hg⟩ := realize (rematched a.b p z)
    (fun i => a.color i.1) (fun i => a.gray i.1) h
  refine ⟨n,inst,_,g,y,a.over ∘ f,hb,?_,?_,?_,?_⟩
  · intro i
    rw [compose,hc]
    exact a.left _
  · intro i
    rw [compose,hg]
    exact a.right _
  · intro i
    exact ⟨simple_of (hc i) (a.color _).1,by rw [length_of (hc i)]; exact (a.color _).2⟩
  intro i
  exact ⟨simple_of (hg i) (a.gray _).1,by rw [length_of (hg i)]; exact (a.gray _).2⟩

end UniqueShortestPaths.Twist
