import PublicGoods.CheckerCost
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy
variable {n k b d : ℕ}

theorem paid {L : Job d} {t : Ticket L} {r : Meter} (h : (bill b t r).verified = true) :
    Verify L t ∧ r.verified = true :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,
    (Bool.and_eq_true_iff.mp h).2⟩

theorem accepted_loop (f : Provider) (D : Data n k) (hd : Valid D) (a : QV n) (ha : feasibleQ a)
    (hz : (economy D hd).u 0 ≤ (economy D hd).u (liftQ a)) (m : ℕ)
    (ids : List (Fin n)) (S : Finset (Fin n)) (he : ids.toFinset = S)
    (hn : S.Nonempty) (hk : S.card ≤ m) (hs : (economy D hd).Survive (liftQ a) S)
    (ok : (loopLP f b D a m ids).verified = true) :
    (loopLP f b D a m ids).answer = true ↔ (economy D hd).Core (liftQ a) := by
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
    let u := f (gainJob D a a ids)
    have hab := (feasible_iff _).mp ha
    rw [loopLP] at ok ⊢
    dsimp only at ok ⊢
    obtain ⟨hu,ok'⟩ := paid ok
    obtain ⟨hx,hf,hgu⟩ := gain_reply D hd a ha ids hu
    let g : GainOut F c t := ⟨restrict S (liftQ u.x),u.z,hgu.1,hgu.2.symm⟩
    by_cases hv : 0 < u.z
    · rw [ite_eq_left hv]
      have hl := pad_le S hab.1 g.opt.1
      have h : 0 < g.value := Rat.cast_pos.mpr hv
      have hb : E.Blocks (liftQ a) (S : Set (Fin n)) (pad S g.x) :=
        ⟨hn,⟨hl.1,hl.2.trans hab.2⟩,pad_sup S g.x,
          fun i hi => sub_pos.mp (gain_lt.mp (h.trans_eq g.eq) ⟨i,hi⟩)⟩
      exact iff_of_false (by simp [bill,stop]) (fun hc => hc _ _ hb)
    rw [ite_eq_right hv] at ok' ⊢
    have hg : F.gain t g.x ≤ 0 := g.eq.ge.trans (Rat.cast_nonpos.mpr (le_of_not_gt hv))
    have hno := (lemma18 (restrict_box S hab) (E.project_bound S hab) g.opt hg).2
    obtain ⟨hp,ok''⟩ := paid ok'
    obtain ⟨hl,ok'''⟩ := paid ok''
    let v := f (priceJob D ids u.x)
    let w := decode (grid D ids u.x) v
    have hw := price_reply D hd ids u.x hx hf hno v hp
    let l := f (packJob ids w u.x)
    let r : PackOut S g.x (price S w) := ⟨liftPack (-l.z,l.x),pack_reply ids w u.x hx l hl⟩
    obtain ⟨hs',hcard,hne⟩ := pack_progress hab hs g.opt hg (multiplier_price hw) r
    by_cases hr : 0 < -l.z
    · rw [ite_eq_left hr] at ok''' ⊢
      have hh : 0 < r.val.1 := Rat.cast_pos.mpr hr
      exact ih (nextIds l.x) (positiveSet r.val.2) (next_eq _) (hne.mpr hh)
        (Nat.le_of_lt_succ (hcard.trans_le hk)) hs' ok'''
    rw [ite_eq_right hr]
    have hh : ¬0 < r.val.1 := fun e => hr (Rat.cast_pos.mp e)
    exact iff_of_true rfl (none_left hz (fun h' => hh (hne.mp h')) hs')

theorem accepted [NeZero n] (f : Provider) (D : Data n k) (a : QV n)
    (r : Meter) (hr : complete f b D a = some r) (ok : r.verified = true) :
    ∃ hd : Valid D, feasibleQ a ∧ (r.answer = true ↔ (economy D hd).Core (liftQ a)) := by
  unfold complete at hr
  split at hr
  next hv =>
    obtain rfl := Option.some.inj hr
    obtain ⟨ha,he,hl,hu⟩ := of_decide_eq_true hv
    have hd : Valid D := by
      refine ⟨he,hl,fun i => ?_⟩
      have hc := hu i
      exact (range_reply D i _ (of_decide_eq_true (Bool.and_eq_true_iff.mp hc.1).2)).mp hc.2
    refine ⟨hd,ha,?_⟩
    let E := economy D hd
    simp only [reduceLP] at ok ⊢
    obtain ⟨hz,hg⟩ := paid ok
    let z := f (floorJob D a)
    obtain ⟨hz1,hz2⟩ := floor_reply D a z hz
    by_cases h : z.z < 0
    · rw [ite_eq_left h]
      refine iff_of_false (by simp [bill,stop]) fun hc => ?_
      exact (Rat.cast_lt_zero.mpr h : (z.z:ℝ) < 0).not_ge
        (hz2 (show (0:ℝ) ∈ FloorLP (E.u (liftQ a) - E.u 0) from
          fun i => sub_nonneg.mpr (hc.ir.zero.2 i)))
    rw [ite_eq_right h] at hg ⊢
    have h0 : E.u 0 ≤ E.u (liftQ a) := fun i =>
      sub_nonneg.mp ((Rat.cast_nonneg.mpr (le_of_not_gt h)).trans (hz1 i))
    obtain ⟨ho,hh⟩ := paid hg
    let u := f (gainJob D a 1 (List.finRange n))
    obtain ⟨hop,heq⟩ := grand_reply D hd a u ho
    by_cases hv : 0 < u.z
    · rw [ite_eq_left hv]
      exact iff_of_false (by simp [bill,stop]) fun hc =>
        hc.weak _ hop.1 (fun i => sub_pos.mp (gain_lt.mp
          ((Rat.cast_pos.mpr hv).trans_eq heq.symm) i))
    rw [ite_eq_right hv] at hh ⊢
    have hw : E.WeakPareto (liftQ a) := by
      intro y hy h'
      exact (Rat.cast_nonpos.mpr (le_of_not_gt hv) : (u.z:ℝ) ≤ 0).not_gt
        (((gain_lt.mpr (fun i => sub_pos.mpr (h' i))).trans_le (hop.2 hy)).trans_eq heq)
    exact accepted_loop f D hd a ha h0 n (List.finRange n) Finset.univ (by ext; simp)
      Finset.univ_nonempty (by simp) (survive_all ((feasible_iff _).mp ha) hw) hh
  contradiction
end PublicGoods.Exact.Bits
