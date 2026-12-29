import CalibCode
namespace GraphRegularity.Gate.Calib
open Machine Addr Occ.Word Cost
variable {n b : ℕ} {A : MatrixQ n} {C ε : ℚ} {e : Env}
theorem larger (n b : ℕ) : b ≤ bits n b := le_trans (Nat.le_add_right _ _) (large n b)
theorem maxBound (hc : Bits b (C:ℝ)) : Bits b ((max 1 C:ℚ):ℝ) := by
  have g := maxBits hc
  rwa [(maxBill hc).exactOut] at g
theorem small (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    Bits (bits n b) ((delta A C ε):ℝ) := by
  have g := tolBits h WL.oneBit (maxBound hc) he
  rw [(tolBill h WL.oneBit (maxBound hc) he).exactOut] at g
  rw [delta,Rat.cast_div,Rat.cast_natCast]
  exact g.div (Bits.nat le_rfl)
def lane (z : Bool) := each .p (body z ⋉ .save)
def blank := each .p (zero ⋉ .save)
def laneTime (n w : ℕ) := eachTime n (bodyTime n w + saveTime w (residualOps n)+1)
def blankTime (n w : ℕ) := eachTime n (Addr.cap n w + saveTime w (residualOps n)+1)
theorem laneT [NeZero n] (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (hm : e.mem = memory (width n b) (input A C ε)) :
    Runs (lane (decide (1≤C))) (laneTime n (width n b)) (fresh n) e [] (fresh n)
      (store e (vcode (width n b) (fun _ : Fin n => delta A C ε))) [] := by
  rw [vcode_eq]
  unfold lane laneTime
  apply batch (n := n) (r := fresh n) .p rfl (by decide) rfl
  intro i t
  have a := (loopReady n).set .p i.val (.inl rfl)
  have v := valid h (maxBound hc) he
  have u := commit (bodyT a (e := store e t) hm i ⟨by simp [put],by decide,by decide⟩) v.1 v.2
  dsimp only at u
  rw [eq] at u
  exact u
theorem blankT (hm : e.mem = memory (width n b) (input A C ε)) :
    Runs blank (blankTime n (width n b)) (fresh n) e [] (fresh n)
      (store e (vcode (width n b) (fun _ : Fin n => 0))) [] := by
  rw [vcode_eq]
  unfold blank blankTime
  apply batch (n := n) (r := fresh n) .p rfl (by decide) rfl
  intro i t
  have a := (loopReady n).set .p i.val (.inl rfl)
  unfold memory at hm
  exact commit (b := nextWidth n (bits n b)) (K:=residualOps n) (zeroT a.toReady (e:=store e t) hm)
    (by change Bits _ ((0:ℚ):ℝ); rw [Rat.cast_zero]; exact Bits.zero) (Nat.zero_le _)
end GraphRegularity.Gate.Calib
