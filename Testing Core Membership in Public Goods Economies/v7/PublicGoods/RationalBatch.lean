import PublicGoods.RationalRounds
set_option autoImplicit false
namespace PublicGoods.Exact
open Economy Economy.Transport
variable {n k : ℕ} [NeZero n]

theorem batchQ_spec (D : Data n k) (hd : Valid D) (a : QV n) (ha : feasibleQ a) :
    let r := batchQ D a
    let E := economy D hd
    Follows (Transport.controller E (liftQ a) ((feasible_iff _).mp ha)).code r.answer r.calls ∧
      (r.answer = true ↔ E.Core (liftQ a)) ∧ r.calls ≤ 3*n+2 := by
  have bound := batchQ_bound D a
  suffices h : Follows (Transport.controller (economy D hd) (liftQ a) ((feasible_iff _).mp ha)).code
      (batchQ D a).answer (batchQ D a).calls ∧
      ((batchQ D a).answer = true ↔ (economy D hd).Core (liftQ a)) from ⟨h.1,h.2,bound⟩
  let E := economy D hd
  let b := liftQ a
  let z : FloorOut (E.u b - E.u 0) := ⟨floorQ D a,floor_spec D a⟩
  unfold batchQ
  by_cases hz : floorQ D a < 0
  · rw [ite_eq_left hz]
    have h : z.val < 0 := Rat.cast_lt_zero.mpr hz
    refine ⟨Follows.ask z (.yes h (.halt false)),iff_of_false (by decide) ?_⟩
    intro hc
    exact h.not_ge (z.prop.2 (show (0:ℝ) ∈ FloorLP (E.u b-E.u 0) from
      fun i => sub_nonneg.mpr (hc.ir.zero.2 i)))
  rw [ite_eq_right hz]
  have h : ¬z.val < 0 := fun e => hz (Rat.cast_lt_zero.mp e)
  have hz' : E.u 0 ≤ E.u b := fun i => sub_nonneg.mp ((le_of_not_gt h).trans (z.prop.1 i))
  let u := Exact.gain D a (List.finRange n)
  have ho := grand_spec D hd a ha
  let g : GainOut E 1 (E.u b) := ⟨liftQ u.point,u.value,ho.1,ho.2.symm⟩
  by_cases hv : 0 < u.value
  · rw [ite_eq_left hv]
    have hg : 0 < g.value := Rat.cast_pos.mpr hv
    exact ⟨Follows.ask z (.no h (.ask g (.yes hg (.halt false)))),
      iff_of_false (by decide) (fun hc => hc.weak _ g.opt.1
        (fun i => sub_pos.mp (gain_lt.mp (hg.trans_eq g.eq) i)))⟩
  rw [ite_eq_right hv]
  have hg : ¬0 < g.value := fun e => hv (Rat.cast_pos.mp e)
  have hw : E.WeakPareto b := by
    intro y hy hi
    exact hg (((gain_lt.mpr (fun i => sub_pos.mpr (hi i))).trans_le
      (show E.gain (E.u b) y ≤ E.gain (E.u b) g.x from g.opt.2 hy)).trans_eq g.eq.symm)
  have hab := (feasible_iff _).mp ha
  have hrec := iterate_spec D hd a ha hz' (Fintype.card (Fin n)) (List.finRange n) Finset.univ
    (by ext; simp) Finset.univ_nonempty Finset.card_univ.le (survive_all hab hw)
  rw [show iterate D a n (List.finRange n) =
    iterate D a (Fintype.card (Fin n)) (List.finRange n) by rw [Fintype.card_fin]]
  exact ⟨Follows.ask z (.no h (.ask g (.no hg hrec.1))),hrec.2⟩

theorem validatedBatch_spec (D : Data n k) (a : QV n) (r : Count)
    (h : validatedBatch D a = some r) :
    ∃ hd : Valid D, ∃ ha : liftQ a ∈ Box,
      Follows (Transport.controller (economy D hd) (liftQ a) ha).code r.answer r.calls ∧
      (r.answer = true ↔ (economy D hd).Core (liftQ a)) ∧ r.calls ≤ 3*n+2 := by
  unfold validatedBatch at h
  split at h
  next hv =>
    obtain rfl := Option.some.inj h
    exact ⟨hv.2,(feasible_iff _).mp hv.1,batchQ_spec D hv.2 a hv.1⟩
  contradiction
end PublicGoods.Exact
