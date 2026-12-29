import PublicGoods.Control
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {S : Finset ι} {E : Economy ι} {a : Vec ι}

def roundPlan (ha : a ∈ Box) (hn : S.Nonempty) (q t : ℕ)
    (drop : ∀ i : S, (∀ b, (E.project S).Possible (restrict S a) (restrict S (E.u a)) b →
        b i = 0) → Plan (E.Core a) S q t) :
    Plan (E.Core a) S (q+5) (t+7) := by
  haveI : Nonempty S := hn.to_subtype
  let F := E.project S
  let c := restrict S a
  let u := restrict S (E.u a)
  have hc := restrict_box S ha
  refine Plan.ask (.gain F c u hc) fun g => ?_
  refine Plan.test 0 g.value (fun h => ?_) (fun h => ?_)
  · have hg := h.trans_eq g.eq
    have hl := pad_le S ha.1 g.opt.1
    have hb : E.Blocks a (S : Set ι) (pad S g.x) :=
      ⟨hn,⟨hl.1,hl.2.trans ha.2⟩,pad_sup S g.x,fun i hi => sub_pos.mp (gain_lt.mp hg ⟨i,hi⟩)⟩
    exact (Plan.reject (fun hcore => hcore _ _ hb)).relax (by omega) (by omega)
  have hg : F.gain u g.x ≤ 0 := g.eq.ge.trans (le_of_not_gt h)
  have bound : ∀ b, F.Possible c u b → b ≤ g.x :=
    fun _ hb => lemma19 hc g.opt hg hb.1 hb.2
  refine Plan.ask (.label g.x) fun j => ?_
  refine Plan.test 0 j.value (fun hp => ?_) (fun hz => ?_)
  · have hx : ∀ i, 0 < g.x i := fun i => hp.trans_le (j.min i)
    have hbox : g.x ∈ Box := ⟨g.opt.1.1,g.opt.1.2.trans hc.2⟩
    have h18 := lemma18 hc (E.project_bound S ha) g.opt hg
    refine Plan.ask (.dual F g.x hbox h18.2) fun p => ?_
    have hpr := multiplier_price p.prop
    have hne : (LP g.x p.val 0).Nonempty := (hit_exists hpr hx).imp fun _ h => h.1
    refine Plan.ask (.linear g.x p.val hne) fun v => ?_
    refine Plan.ask (.label (g.x - v.val)) fun k => drop k.index ?_
    obtain ⟨i,hi⟩ := lp_optimal_hits hpr hx v.prop.1 v.prop.2
    have he := k.min i
    rw [k.eq,Pi.sub_apply,Pi.sub_apply,hi,sub_self] at he
    have hit := le_antisymm (v.prop.1.1.2 k.index) (sub_nonpos.mp he)
    intro b hb
    exact lemma21 hpr hbox v.prop.1 hit ⟨hb.1.1,bound b hb⟩
      (fun l hl => (h18.1 l).trans_lt (hb.2 l hl))
  refine (drop j.index ?_).relax (by omega) (by omega)
  intro b hb
  exact le_antisymm (((bound b hb) j.index).trans (j.eq.ge.trans (le_of_not_gt hz))) (hb.1.1 _)

def cyclePlan (ha : a ∈ Box) (hz : E.u 0 ≤ E.u a) (n : ℕ) :
    ∀ S : Finset ι, S.card = n → E.Survive a S → Plan (E.Core a) S (5*n) (11*n+2) := by
  induction n with
  | zero =>
    intro S he hs
    refine Plan.check (fun hn => ?_) (fun hn => Plan.accept (none_left hz hn hs))
    exact False.elim ((Finset.card_pos.mpr hn).ne he.symm)
  | succ n ih =>
    intro S he hs
    refine Plan.check (fun hn => ?_) (fun hn => (Plan.accept (none_left hz hn hs)).relax
      (by omega) (by omega))
    refine (roundPlan ha hn (5*n) (11*n+2+3) (fun i hi => ?_)).relax (by omega) (by omega)
    exact Plan.clear i (ih _ (Nat.add_right_cancel ((clear_simulation i).2.trans he))
      (after_delete hs i hi))

variable [Nonempty ι]

def controller (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    Plan (E.Core a) (Finset.univ : Finset ι) (5*Fintype.card ι + 2) (11*Fintype.card ι + 6) := by
  refine Plan.ask (.label (E.u a - E.u 0)) fun i => ?_
  refine Plan.test i.value 0 (fun h => ?_) (fun h => ?_)
  · rw [i.eq,Pi.sub_apply] at h
    exact (Plan.reject (fun hc => (sub_neg.mp h).not_ge (hc.ir.zero.2 i.index))).relax
      (by omega) (by omega)
  have hz : E.u 0 ≤ E.u a := fun j => sub_nonneg.mp ((le_of_not_gt h).trans (i.min j))
  refine Plan.ask (.gain E 1 (E.u a) ⟨zero_le_one,le_rfl⟩) fun g => ?_
  refine Plan.test 0 g.value (fun hg => ?_) (fun hg => ?_)
  · exact (Plan.reject (fun hc => hc.weak _ g.opt.1
      (fun j => sub_pos.mp (gain_lt.mp (hg.trans_eq g.eq) j)))).relax (by omega) (by omega)
  have hw : E.WeakPareto a := by
    intro b hb hi
    exact hg (((gain_lt.mpr (fun j => sub_pos.mpr (hi j))).trans_le
      (show E.gain (E.u a) b ≤ E.gain (E.u a) g.x from g.opt.2 hb)).trans_eq g.eq.symm)
  exact cyclePlan ha hz _ _ Finset.card_univ (survive_all ha hw)

/-- Initialize counter and cursor, loop over flags, then exit the loop. -/
def initSteps : ℕ → ℕ
  | 0 => 3
  | n+1 => initSteps n + 3

theorem init_count (n : ℕ) : initSteps n = 3*n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initSteps,ih]; omega

def machine (o : Solver) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) : Report :=
  ((controller E a ha).code.run o).inc 0 (initSteps (Fintype.card ι))

theorem theorem17_finite (o : Solver) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    let r := machine o E a ha
    (r.answer = true ↔ E.Core a) ∧ r.calls ≤ 5 * Fintype.card ι + 2 ∧
      r.steps ≤ 14 * Fintype.card ι + 9 := by
  have h := ((controller E a ha).spec o).inc 0 (initSteps (Fintype.card ι))
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  rw [init_count]
  omega
end PublicGoods.Economy

