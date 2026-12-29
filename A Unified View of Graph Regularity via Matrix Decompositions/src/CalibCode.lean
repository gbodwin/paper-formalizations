import CalibMath
namespace GraphRegularity.Gate.Calib
open Machine Addr Occ.Word Cost
variable {n w : ℕ} {A : MatrixQ n} {C ε : ℚ} {r : Bank} {e : Env}
def whole := Addr.total .i zero (Addr.total .j zero (getM .i .j))
def diagonal := Addr.total .i zero (getM .i .i)
def body (z : Bool) := bin .div (bin .mul (bin .mul (getV 2 .p) (getV 1 .p))
  (bin .mul (if z then getV 0 .p else one) (bin .div (bin .plus whole diagonal) (getV 3 .p)))) (getV 4 .p)
def bodyTime (n w : ℕ) :=
  let k := Addr.cap n w
  let d := sumTime n k k
  let s := sumTime n k d
  binTime (binTime (binTime k k) (binTime k (binTime (binTime s d) k))) k
theorem bodyT (h : Loop n r) (hm : e.mem = memory w (input A C ε)) (i : Fin n) (hi : Ref r .p i) :
    Builds r e w (body (decide ((1:ℚ)≤C))) (bodyTime n w) (expression A (max 1 C) ε) := by
  unfold memory at hm
  have four := vectorT h.toReady hm (t:=2) (v:= fun _ => (4:ℚ)) rfl (by decide) hi
  have ep := vectorT h.toReady hm (t:=1) (v:= fun _ => ε) rfl (by decide) hi
  have two := vectorT h.toReady hm (t:=3) (v:= fun _ => (2:ℚ)) rfl (by decide) hi
  have size := vectorT h.toReady hm (t:=4) (v:= fun _ => (n:ℚ)) rfl (by decide) hi
  apply Builds.binT .div _ size
  apply Builds.binT .mul (Builds.binT .mul four ep)
  apply Builds.binT .mul
  · by_cases t : 1 ≤ C
    · rw [decide_eq_true t,max_eq_right t]
      exact vectorT h.toReady hm (t:=0) (v:= fun _ => C) rfl (by decide) hi
    · rw [decide_eq_false t,max_eq_left (le_of_not_ge t)]
      exact oneT h.toReady hm
  apply Builds.binT .div _ two
  apply Builds.binT .plus
  · apply doubleT h hm
    intro t i j ht u v _
    exact matrixT ht hm u v
  · apply totalT .i h.hn (by decide) h.hi (zeroT h.toReady hm)
    intro j
    have a := h.toReady.set .i j.val (by decide) (by decide) (by decide)
    have u : Ref (put r .i j.val) .i j := ⟨by simp [put],by decide,by decide⟩
    exact matrixT a hm u u
end GraphRegularity.Gate.Calib
