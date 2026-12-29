import UniqueShortestPaths.Integral
import UniqueShortestPaths.Sides

/-! §4.2. Expand the integer comparison certificate into pairs of labeled
polygons. A cycle gets a fresh copy of an incident prescribed path. Each
right face has a label outside the whole prescribed system. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {I V : Type*}

theorem Path.same_singleton {p : Path V} (hs : p.Simple) (he : p.source = p.target) :
    p = last p.source := by
  cases p with
  | last => rfl
  | step a p => exact False.elim ((List.nodup_cons.mp hs).1 ((show p.target = a from he.symm) ▸ p.target_mem))

theorem Consistent.unique {P : I → Path V} (hc : Consistent P) (hs : ∀ i, (P i).Simple)
    (i j : I) (h : (P i).source = (P j).source) (k : (P i).target = (P j).target) :
    P i = P j := by
  by_cases he : (P i).source = (P i).target
  · exact (Path.same_singleton (hs i) he).trans ((congrArg Path.last h).trans
      (Path.same_singleton (hs j) (h.symm.trans (he.trans k))).symm)
  exact hc i j _ _ (List.infix_refl _) (List.infix_refl _) h k he

structure Change (P : I → Path V) (i : I) (q : Path V) : Prop where
  start : q.source = (P i).source
  finish : q.target = (P i).target
  proper : q.Proper
  different : q ≠ P i

theorem Change.fresh {P : I → Path V} {i q} (h : Change P i q)
    (hs : ∀ j, (P j).Simple) (hc : Consistent P) : q ∉ Set.range P := by
  rintro ⟨j,rfl⟩
  exact h.different (hc.unique hs _ _ h.start h.finish)

variable [Fintype V] [Fintype I] {P : I → Path V}

theorem cycle_anchor (n : Rows P → ℕ) (hz : ∑ j, (n j : ℝ) • matrix P j = 0)
    (c : {q : Path V // q.Circuit}) (hn : 0 < n (.inr c)) :
    ∃ i, c.val.source ∈ (P i).nodes := by
  obtain ⟨p,hp⟩ := c
  obtain ⟨a,q,rfl,ha,ht,hq⟩ := hp
  let e : Arc V := ⟨(a,q.source),ha⟩
  by_contra h
  have nn (i : I) : (P i).flow e = 0 := le_antisymm
    (le_of_not_gt fun he => h ⟨i,Path.source_of_flow he⟩) ((P i).nonneg e)
  have ht : 0 < (∑ j, (n j : ℝ) • matrix P j) e := by
    rw [Finset.sum_apply]
    refine sum_pos' ?_ ⟨.inr ⟨.step a q,by exact ⟨a,q,rfl,ha,ht,hq⟩⟩,
      mem_univ _,mul_pos (by exact_mod_cast hn) (Path.flow_head ha)⟩
    rintro (j|c) _
    · simp only [Pi.smul_apply,smul_eq_mul,matrix,Pi.sub_apply,nn,sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (j.val.2.nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (c.val.nonneg _)
  rw [hz] at ht
  exact lt_irrefl _ ht

theorem realize_row (hs : ∀ i, (P i).Simple) (n : Rows P → ℕ)
    (hz : ∑ j, (n j : ℝ) • matrix P j = 0) (j : Rows P) (hn : 0 < n j) :
    ∃ i q, Change P i q ∧ q.flow - (P i).flow = matrix P j := by
  cases j with
  | inl x =>
    obtain ⟨a,b,c,d⟩ := x.property
    exact ⟨x.val.1,x.val.2,⟨a,b,Path.simple_proper c,d⟩,rfl⟩
  | inr c =>
    obtain ⟨i,hi⟩ := cycle_anchor n hz c hn
    obtain ⟨p,hp⟩ := c
    obtain ⟨a,q,rfl,ha,ht,hq⟩ := hp
    have hc : (Path.step a q).Proper := ⟨ha,Path.simple_proper hq⟩
    have hl : 1 < (Path.step a q).nodes.length := by cases q <;> simp [Path.nodes]
    obtain ⟨r,rs,rt,rp,rf,rl⟩ := Path.detour (Path.simple_proper (hs i)) hc ht hl hi
    exact ⟨i,r,⟨rs,rt,rp,by intro h; rw [h] at rl; exact lt_irrefl _ rl⟩,
      by rw [rf,add_sub_cancel_left]; rfl⟩

abbrev Copies (n : Rows P → ℕ) := Σ j, Fin (n j)

theorem paired_faces (hs : ∀ i, (P i).Simple) (hn : ¬ Strong P) :
    ∃ (n : Rows P → ℕ) (k : Copies n → I) (Q : Copies n → Path V),
      Nonempty (Copies n) ∧ (∀ x, Change P (k x) (Q x)) ∧
      ∑ x, (P (k x)).flow = ∑ x, (Q x).flow := by
  obtain ⟨n,⟨i,hi⟩,hz⟩ := integral_comparison hs hn
  choose k Q h using fun x : Copies n => realize_row hs n hz x.1 (Nat.zero_lt_of_lt x.2.isLt)
  refine ⟨n,k,Q,⟨⟨i,⟨0,hi⟩⟩⟩,fun x => (h x).1,?_⟩
  symm
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [fun x => (h x).2]
  rw [Fintype.sum_sigma]
  simpa [sum_const,Nat.cast_smul_eq_nsmul] using hz
end UniqueShortestPaths
