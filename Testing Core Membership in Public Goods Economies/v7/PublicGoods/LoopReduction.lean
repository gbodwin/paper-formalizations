import PublicGoods.Metered
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy Economy.Transport
variable {n k b : ℕ}

theorem loop_reduction (f : Provider) (ho : Standard f) (D : Data n k) (hd : Valid D) (a : QV n) (ha : feasibleQ a)
    (hinput : Input b D a) (hz : (economy D hd).u 0 ≤ (economy D hd).u (liftQ a)) (m : ℕ)
    (ids : List (Fin n)) (hi : ids.length ≤ n) (S : Finset (Fin n)) (he : ids.toFinset = S)
    (hn : S.Nonempty) (hk : S.card ≤ m) (hs : (economy D hd).Survive (liftQ a) S) :
    let r := loopLP f b D a m ids
    Follows (rounds ((feasible_iff _).mp ha) hz m S hn hk hs).code r.answer r.calls ∧
      (r.answer = true ↔ (economy D hd).Core (liftQ a)) ∧
      Within (3*m) (m*iteration n k b) r := by
  induction m generalizing ids S with
  | zero => exact False.elim ((Finset.card_pos.mpr hn).not_ge hk)
  | succ m ih =>
    subst S
    have : Nonempty ids.toFinset := hn.to_subtype
    let S := ids.toFinset
    let E := economy D hd
    let F := E.project S
    let c := restrict S (liftQ a)
    let t := restrict S (E.u (liftQ a))
    have hgc := gain_cost hinput ha hinput.2 (ids := ids) (by intro e; simp [e] at hn) hi
    let u := f (gainJob D a a ids)
    have hab := (feasible_iff _).mp ha
    obtain ⟨hx,hf,hgu⟩ := gain_reply D hd a ha ids (hgc.reply ho).1
    let g : GainOut F c t := ⟨restrict S (liftQ u.x),u.z,hgu.1,hgu.2.symm⟩
    rw [loopLP]
    dsimp only
    by_cases hv : 0 < u.z
    · rw [ite_eq_left hv]
      have h : (0 : ℝ) < g.value := Rat.cast_pos.mpr hv
      refine ⟨Follows.ask g (.yes h (.halt false)),iff_of_false (by simp [bill,stop]) ?_,
        ((done false).pay ho hgc).relax (by omega) (by rw [Nat.succ_mul]; unfold iteration; omega)⟩
      have hl := pad_le S hab.1 g.opt.1
      have hb : E.Blocks (liftQ a) (S : Set (Fin n)) (pad S g.x) :=
        ⟨hn,⟨hl.1,hl.2.trans hab.2⟩,pad_sup S g.x,
          fun i hi => sub_pos.mp (gain_lt.mp (h.trans_eq g.eq) ⟨i,hi⟩)⟩
      exact fun hc => hc _ _ hb
    rw [ite_eq_right hv]
    have h : ¬(0 : ℝ) < g.value := fun h => hv (Rat.cast_pos.mp h)
    have hg : F.gain t g.x ≤ 0 := g.eq.ge.trans (le_of_not_gt h)
    have hc := restrict_box S hab
    have hno := (lemma18 hc (E.project_bound S hab) g.opt hg).2
    have hpc := price_cost hinput (x := u.x) (hgc.reply ho).2.1.2.1 hn hi
    let v := f (priceJob D ids u.x)
    let w := decode (grid D ids u.x) v
    have hw := price_reply D hd ids u.x hx hf hno v (hpc.reply ho).1
    let p : {p // F.Multiplier g.x p 0} := ⟨price S w,hw⟩
    have hrc := pack_cost ho hx (hgc.reply ho).2.1.2.1 hi hpc
    let l := f (packJob ids w u.x)
    let out : ℚ × QV n := (-l.z,l.x)
    let r : PackOut S g.x p.val := ⟨liftPack out,pack_reply ids w u.x hx l (hrc.reply ho).1⟩
    have step := pack_progress hab hs g.opt hg (multiplier_price p.prop) r
    have hs' := step.1
    have hcard : (positiveSet r.val.2).card < ids.toFinset.card := step.2.1
    have hne := step.2.2
    by_cases hr : 0 < out.1
    · rw [ite_eq_left hr]
      have hh : 0 < r.val.1 := Rat.cast_pos.mpr hr
      have recu := ih (nextIds out.2) ((List.length_filter_le _ _).trans_eq List.length_finRange) (positiveSet r.val.2) (next_eq _) (hne.mpr hh) (by omega) hs'
      exact ⟨Follows.ask g (.no h (.ask p (.ask r (.yes hh recu.1)))),recu.2.1,
        (((recu.2.2.pay ho hrc).pay ho hpc).pay ho hgc).relax (by omega)
          (by rw [Nat.succ_mul]; unfold iteration; omega)⟩
    rw [ite_eq_right hr]
    have hh : ¬0 < r.val.1 := fun h' => hr (Rat.cast_pos.mp h')
    exact ⟨Follows.ask g (.no h (.ask p (.ask r (.no hh (.halt true))))),
      iff_of_true rfl (none_left hz (fun h' => hh (hne.mp h')) hs'),
      ((((done true).pay ho hrc).pay ho hpc).pay ho hgc).relax (by omega)
        (by rw [Nat.succ_mul]; unfold iteration; omega)⟩

end PublicGoods.Exact.Bits
