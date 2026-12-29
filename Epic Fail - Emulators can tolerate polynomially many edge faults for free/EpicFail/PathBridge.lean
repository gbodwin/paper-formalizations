import EpicFail.Solver
noncomputable section
namespace EpicFail.Search
open EpicFail.Odd EpicFail.Cover
variable {V : Type*} [DecidableEq V] {J F P : Edges V} {xs : List V}
  {x v : V} {l : List V} {t k d : ℕ}

omit [DecidableEq V] in
theorem Path.toWalk (p : Path J x v l) :
    ∃ w : (SimpleGraph.completeGraph V).Walk x v, w.support = x::l ∧ w.edges = edges x l := by
  induction l generalizing x with
  | nil =>
    have eq : x = v := p.finish
    subst x
    exact ⟨.nil,rfl,rfl⟩
  | cons y l ih =>
    have hn := List.nodup_cons.mp p.simple
    have adj : (SimpleGraph.completeGraph V).Adj x y := by
      change x ≠ y
      rintro rfl
      exact hn.1 (by simp)
    obtain ⟨w,hw,he⟩ := ih (x := y)
      ⟨fun _ h => p.inc _ (List.mem_cons_of_mem _ h),by rw [← p.finish,List.getLastD_cons],hn.2⟩
    exact ⟨.cons adj w,by rw [SimpleGraph.Walk.support_cons,hw],
      by rw [SimpleGraph.Walk.edges_cons,he,edges]⟩

omit [DecidableEq V] in
theorem fromWalk {G : SimpleGraph V} (w : G.Walk x v) (hw : w.IsPath)
    (inc : ∀ a ∈ w.edges, a ∈ J) :
    ∃ l, Path J x v l ∧ w.support = x::l ∧ w.edges = edges x l := by
  induction w with
  | nil => exact ⟨[],⟨by simp [Within,edges],rfl,by simp⟩,rfl,rfl⟩
  | @cons x y v h w ih =>
    obtain ⟨l,p,hs,he⟩ := ih hw.of_cons (fun _ g => inc _ (List.mem_cons_of_mem _ g))
    refine ⟨y::l,⟨?_,by rw [List.getLastD_cons,p.finish],?_⟩,?_,?_⟩
    · intro a ha
      apply inc
      rw [SimpleGraph.Walk.edges_cons,he]; exact ha
    · simpa only [SimpleGraph.Walk.support_cons,hs] using hw.support_nodup
    · rw [SimpleGraph.Walk.support_cons,hs]
    · rw [SimpleGraph.Walk.edges_cons,he,edges]

theorem closes (p : Path J x v l) (ne : x ≠ v) (no : s(x,v) ∉ J) :
    Cycle (insert s(x,v) (used x l)) := by
  obtain ⟨w,hs,he⟩ := p.toWalk
  have adj : (SimpleGraph.completeGraph V).Adj v x := Ne.symm ne
  refine ⟨_,_,.cons adj w,(SimpleGraph.Walk.cons_isCycle_iff w adj).mpr ⟨?_,?_⟩,?_⟩
  · rw [SimpleGraph.Walk.isPath_def,hs]; exact p.simple
  · rw [he,Sym2.eq_swap]
    exact fun h => no (p.inc _ h)
  · rw [SimpleGraph.Walk.edges_cons,he,Sym2.eq_swap (a := v),List.toFinset_cons]; rfl

theorem opens (hc : Cycle (insert s(x,v) P)) (simple : ∀ a, s(a,a) ∉ P) :
    ∃ l, Path P x v l := by
  have hr : Reach P x v := by
    apply reach_from_zero
    have h := hc.bypass (w := fun _ => 0) (Finset.mem_insert_self _ _) (Finset.erase_insert_subset _ _)
    simpa using h
  obtain ⟨w,hw⟩ := hr.walk simple
  obtain ⟨l,p,_⟩ := fromWalk w.bypass w.bypass_isPath
    (fun a ha => hw a (w.edges_bypass_subset_edges ha))
  exact ⟨l,p⟩

theorem feasible_iff (ne : x ≠ v) (simple : ∀ a, s(a,a) ∉ J) (no : s(x,v) ∉ J) :
    Feasible (Demand J s(x,v) k) F ↔ Feasible (Request J x v (2*k-1) k) F := by
  constructor
  · rintro feas _ d ⟨l,p,rfl,h⟩
    apply feas
    refine ⟨p.sub,fun he => no (p.sub he),closes p ne no,?_⟩
    rw [p.size]
    omega
  · rintro feas P d ⟨sub,_,hc,h⟩
    obtain ⟨l,p⟩ := opens hc (fun a ha => simple _ (sub ha))
    have q := p.change (p.sub.trans sub)
    have two := q.two ne no
    have le := Finset.card_le_card p.sub
    rw [p.size] at le
    exact (feas (used x l) d ⟨l,q,rfl,by omega⟩).trans (Finset.card_le_card
      (Finset.inter_subset_inter p.sub (Finset.Subset.refl _)))

theorem cut_guarantee (full : ∀ x, x ∈ xs) (ne : x ≠ v) (simple : ∀ a, s(a,a) ∉ J)
    (no : s(x,v) ∉ J) (k : ℕ) :
    let S := approx J xs x v (2*k-1) k
    S ⊆ J ∧ Feasible (Demand J s(x,v) k) S ∧
      ∀ O, Feasible (Demand J s(x,v) k) O → S.card ≤ (2*k-1)*O.card := by
  obtain ⟨sub,feas,_,_,_,opt⟩ :=
    theorem_seven_two J full ne (show k ≤ 2*k-1 by omega)
  exact ⟨sub,(feasible_iff ne simple no).mpr feas,fun _ ho =>
    (opt _ ((feasible_iff ne simple no).mp ho)).2⟩

end EpicFail.Search
