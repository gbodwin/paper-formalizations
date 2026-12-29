import PublicGoods.Heavy
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy.Transport
variable {ι : Type} [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 1200000

theorem full_rounds (ha : (1:Vec ι) ∈ Box) (hz : (mean ι).u 0 ≤ (mean ι).u 1)
    (k : ℕ) (S : Finset ι) (hn : S.Nonempty) (hk : S.card = k) (hs : (mean ι).Survive 1 S) :
    ((rounds ha hz k S hn hk.le hs).code.run sparse).words = traffic (Fintype.card ι) k := by
  induction k generalizing S with
  | zero => exact False.elim ((Finset.card_pos.mpr hn).ne hk.symm)
  | succ k ih =>
    have : Nonempty S := hn.to_subtype
    let F := (mean ι).project S
    let c := restrict S (1:Vec ι)
    let t := restrict S ((mean ι).u 1)
    let g := sparse (.gain F c t (restrict_box S ha))
    have hg := mean_opt g
    have hh : ¬ 0 < g.value := hg.2.not_gt
    have hx : g.x ∈ Box := ⟨g.opt.1.1,g.opt.1.2.trans (restrict_box S ha).2⟩
    have hnp := (lemma18 (restrict_box S ha) ((mean ι).project_bound S ha) g.opt
      (g.eq.ge.trans hg.2)).2
    let p := sparse (.prices F g.x hx hnp)
    let r := sparse (.residual S g.x p.val hx.1)
    have hstep := pack_progress ha hs g.opt (g.eq.ge.trans hg.2) (multiplier_price p.prop) r
    have hcard : (positiveSet r.val.2).card = k :=
      Nat.add_right_cancel ((sparse_drop p.prop hg.1 (sparse_eq (mean_top S g.x) hx hnp) r).trans hk)
    rw [rounds]
    simp only [Plan.ask,Plan.test,Plan.relax,Program.run]
    rw [dite_eq_right hh]
    simp only [Receipt.charge,Request.words,Fintype.card_coe,hk,Nat.add_zero]
    rw [traffic]
    by_cases h : 0 < r.val.1
    · rw [dite_eq_left h]
      exact congrArg (fun z => z + (Fintype.card ι + 1) + (k+1)^2 + (k+1+1))
        (ih _ (hstep.2.2.mpr h) hcard hstep.1)
    rw [dite_eq_right h]
    have hz' : ¬ (positiveSet r.val.2).Nonempty := fun hn' => h (hstep.2.2.mp hn')
    have hk' := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hz')
    have he : k = 0 := hcard.symm.trans hk'
    apply congrArg (fun z => z + (Fintype.card ι + 1) + (k+1)^2 + (k+1+1))
    rw [he]
    rfl

theorem mean_stable : (mean ι).Core 1 := by
  rintro C x ⟨⟨i,hi⟩,hx,_,hg⟩
  exact (hg i hi).not_ge (div_le_div_of_nonneg_right (mass_strict.monotone hx.2) (by positivity))

theorem exact_payload (ha : (1:Vec ι) ∈ Box) :
    let n := Fintype.card ι
    3 * (decideCore sparse (mean ι) 1 ha).payload.length = n^3 + 6*n^2 + 11*n + 6 := by
  have hz := (mean_stable (ι := ι)).ir.zero.2
  let E := mean ι
  let z := sparse (.floor (E.u 1 - E.u 0))
  have hh : ¬ z.val < 0 := not_lt.mpr (z.prop.2 (show (0:ℝ) ∈ FloorLP (E.u 1-E.u 0)
    from fun i => sub_nonneg.mpr (hz i)))
  let g := sparse (.gain E 1 (E.u 1) ha)
  have hh' : ¬ 0 < g.value := fun hg => mean_stable.weak _ g.opt.1
    (fun i => sub_pos.mp (gain_lt.mp (hg.trans_eq g.eq) i))
  have hfull := full_rounds ha hz _ _ Finset.univ_nonempty Finset.card_univ
    (survive_all ha mean_stable.weak)
  dsimp only
  rw [(batch_bound sparse (mean ι) 1 ha).2.2.2.1]
  simp only [decideCore,controller,Plan.ask,Plan.test,Plan.relax,Program.run]
  rw [dite_eq_right hh,dite_eq_right hh']
  simp only [Receipt.charge,Request.words,Nat.add_zero]
  rw [hfull,mul_add,mul_add,traffic_exact]
  ring

end PublicGoods.Economy.Transport

