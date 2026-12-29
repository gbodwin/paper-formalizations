import PublicGoods.LoopReduction
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
open Economy Economy.Transport
variable {n k c : ℕ} [NeZero n]

theorem reduction (f : Provider) (hf : Standard f) (D : Data n k) (hd : Valid D)
    (a : QV n) (ha : feasibleQ a) (hi : Input c D a) :
    let r := reduceLP f c D a
    let E := economy D hd
    Follows (Transport.controller E (liftQ a) ((feasible_iff _).mp ha)).code r.answer r.calls ∧
      (r.answer = true ↔ E.Core (liftQ a)) ∧ Within (3*n+2) (communication n k c) r := by
  let E := economy D hd
  let b := liftQ a
  let zq := f (floorJob D a)
  have hzq := start_cost hi
  let z : FloorOut (E.u b - E.u 0) := ⟨zq.z,floor_reply D a zq (hzq.reply hf).1⟩
  simp only [reduceLP]
  by_cases hz : zq.z < 0
  · rw [ite_eq_left hz]
    have h : z.val < 0 := Rat.cast_lt_zero.mpr hz
    refine ⟨Follows.ask z (.yes h (.halt false)),iff_of_false (by simp [bill,stop]) ?_,
      ((done false).pay hf hzq).relax (by omega) (by unfold communication opening; omega)⟩
    intro hc
    exact h.not_ge (z.prop.2 (show (0:ℝ) ∈ FloorLP (E.u b-E.u 0) from
      fun i => sub_nonneg.mpr (hc.ir.zero.2 i)))
  rw [ite_eq_right hz]
  have h : ¬z.val < 0 := fun e => hz (Rat.cast_lt_zero.mp e)
  have hz' : E.u 0 ≤ E.u b := fun i => sub_nonneg.mp ((le_of_not_gt h).trans (z.prop.1 i))
  have hgq := gain_cost hi (ones n) (fun _ => Small.one _) (ids := List.finRange n)
    (List.ne_nil_of_mem (List.mem_finRange (0 : Fin n))) List.length_finRange.le
  let u := f (gainJob D a 1 (List.finRange n))
  have ho := grand_reply D hd a u (hgq.reply hf).1
  let g : GainOut E 1 (E.u b) := ⟨liftQ u.x,u.z,ho.1,ho.2.symm⟩
  by_cases hv : 0 < u.z
  · rw [ite_eq_left hv]
    have hg : 0 < g.value := Rat.cast_pos.mpr hv
    exact ⟨Follows.ask z (.no h (.ask g (.yes hg (.halt false)))),
      iff_of_false (by simp [bill,stop]) (fun hc => hc.weak _ g.opt.1
        (fun i => sub_pos.mp (gain_lt.mp (hg.trans_eq g.eq) i))),
      (((done false).pay hf hgq).pay hf hzq).relax (by omega) (by unfold communication opening; omega)⟩
  rw [ite_eq_right hv]
  have hg : ¬0 < g.value := fun e => hv (Rat.cast_pos.mp e)
  have hw : E.WeakPareto b := by
    intro y hy hh
    exact hg (((gain_lt.mpr (fun i => sub_pos.mpr (hh i))).trans_le
      (show E.gain (E.u b) y ≤ E.gain (E.u b) g.x from g.opt.2 hy)).trans_eq g.eq.symm)
  have hab := (feasible_iff _).mp ha
  have hrec := loop_reduction f hf D hd a ha hi hz' (Fintype.card (Fin n)) (List.finRange n)
    List.length_finRange.le Finset.univ (by ext; simp) Finset.univ_nonempty Finset.card_univ.le
    (survive_all hab hw)
  rw [show loopLP f c D a n (List.finRange n) =
    loopLP f c D a (Fintype.card (Fin n)) (List.finRange n) by rw [Fintype.card_fin]]
  exact ⟨Follows.ask z (.no h (.ask g (.no hg hrec.1))),hrec.2.1,
    ((hrec.2.2.pay hf hgq).pay hf hzq).relax (by rw [Fintype.card_fin])
      (by rw [Fintype.card_fin]; unfold communication opening; omega)⟩

end PublicGoods.Exact.Bits
