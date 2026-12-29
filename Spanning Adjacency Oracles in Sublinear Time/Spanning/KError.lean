import Spanning.KFair

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R f B : ℕ} {A D : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {z : RunState (Vertex n)} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}

theorem short (h : Limits n L R) : 2^(L-1) ≤ Fintype.card (Vertex n) := by
  rw [h.lg,Fintype.card_fin]
  exact (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h.nLarge).le

theorem pass_loss (h : Limits n L R) (old : Linked n ds ss)
    (Q j : ℕ) (qp : 0 < Q) (jp : 0 < j)
    (next : RAM.Local n → Op L A) (post : RunState (Vertex n) → Dice D)
    (P : A → Prop) [DecidablePred P] (U : D → Prop) [DecidablePred U] (d : ℚ)
    (finish : ∀ u (w : RunState (Vertex n)), Linked n (u::ds) (w.cur::ss) →
      (next u).loss P ≤ Dice.prob U (post w) + d)
    (r : Rel I o f a z) (room : credits L z * (3*Q*j) ≤ B) :
    (pass I o ds L Q j next f a).loss P ≤
      Dice.prob U (layer I.graph (remaining I.graph ss) L Q j post f z) + (d+B*err n) := by
  have en : 0 ≤ err n := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  induction f generalizing a z B with
  | zero =>
    exact (finish _ _ (r.attach h old)).trans
      (by rw [layer];exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  | succ f ih =>
    rw [pass,layer,← r.1]
    obtain ⟨M,v⟩ := r.2
    split
    · rename_i yes
      have yes' : z.b < L := r.1 ▸ yes
      have hd := (header_test h (a := a) v).2
      simp only [Op.loss]
      by_cases live : (State.pool I.graph z.cur a.b).Nonempty
      · have on := hd.mpr live
        have active := batch_live live (lengthAt Q j a.b)
        rw [ite_eq_left on,dite_eq_left active,Dice.prob]
        let m := lengthAt Q j a.b
        have cap : ∀ w : Fin m → Edge n,
            credits L (State.take z (first (successes (remaining I.graph ss) z.cur a.b) w)) *
              (3*Q*j) + m ≤ B := by
          intro w
          have c := Nat.mul_le_mul_right (3*Q*j)
            (charge_tape (G := remaining I.graph ss) yes' (short h) w)
          rw [Nat.add_mul,← r.1] at c
          exact (Nat.add_le_add le_rfl (charge_length Q j a.b)).trans (c.trans room)
        have fit : m ≤ B := (Nat.le_add_left ..).trans (cap active.choose)
        rw [show d+(B:ℚ)*err n = d+((B-m:ℕ):ℚ)*err n + m*err n by
          rw [Nat.cast_sub fit];ring,← add_assoc]
        apply collect_law h yes v live
        intro w hw
        have legal : ∀ i, w i ∈ I.graph := fun i =>
          (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1
        simp only [Op.loss,update,ready,select_eq old v.model v.valid w legal]
        apply ih _ (Nat.le_sub_of_add_le (cap w))
        apply do_commit h r yes
        intro x eq
        rw [← r.1]
        exact included (first_some eq)
      · have off := mt hd.mp live
        have void := batch_void live
          (show 0 < lengthAt Q j a.b by unfold lengthAt;positivity)
        rw [ite_eq_right off,dite_eq_right void]
        simp only [update,Op.loss]
        apply ih (do_commit h r yes (e := none) (fun _ e => by contradiction))
        exact le_trans (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans
          (charge_advance yes' (short h)))) room
    · exact (finish _ _ (r.attach h old)).trans
        (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))

end Spanning.CertRead
