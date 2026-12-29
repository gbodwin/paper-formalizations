import LinkCeiling
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

def expr (t : ℕ) (p : Params) :=
  let x := Expr.binary .mul (.binary .mul (.lit t) (.lit (p.row 0))) (.lit (p.row 3))
  let y := Expr.binary .mul (.lit (p.row 1)) (.lit (p.row 2))
  Expr.binary .div (.binary .minus (.binary .plus x y) (.lit 1)) y
def code :=
  let x := bin .mul (bin .mul (Orbit.read 2) (Orbit.read 3)) (Orbit.read 6)
  let y := bin .mul (Orbit.read 4) (Orbit.read 5)
  bin .div (bin .minus (bin .plus x y) (Orbit.read 1)) y ⋉ .save
def ticks (W : ℕ) :=
  let x := binTime (binTime (Orbit.cost W 2) (Orbit.cost W 3)) (Orbit.cost W 6)
  let y := binTime (Orbit.cost W 4) (Orbit.cost W 5)
  binTime (binTime (binTime x y) (Orbit.cost W 1)) y + saveTime W (Key.K 4)+1
theorem numerical (p : Params) (t : ℕ) : (expr t p).value = p.ratio t := by
  simp [expr,Expr.value,eval,Params.ratio,Params.top,Params.base,Params.row]
theorem evaluate {p : Params} (h : Legal 4 w p.row) (t : ℕ) :
    let W := target 4 w t
    let m := Balanced.Buffer.buf W t p.row
    Key.Good W (p.ratio t) ∧ Within Addr.step (ticks W) (.go [code] (fresh 4) ⟨m,[],[]⟩ [])
      (.go [] (fresh 4) ⟨m,[],record W (p.ratio t)⟩ []) := by
  intro W m
  let e := (⟨m,[],[]⟩ : Env)
  have g : e.mem = table W (Balanced.Buffer.data t p.row) := rfl
  have a := (loopReady 4).toReady
  have u := Orbit.readT a g (i:=1) (x:=1) rfl
  have f := Orbit.readT a g (i:=2) (x:=t) rfl
  have x := Builds.binT .mul (Builds.binT .mul f (Orbit.readT a g (i:=3) (x:=p.row 0) rfl))
    (Orbit.readT a g (i:=6) (x:=p.row 3) rfl)
  have y := Builds.binT .mul (Orbit.readT a g (i:=4) (x:=p.row 1) rfl)
    (Orbit.readT a g (i:=5) (x:=p.row 2) rfl)
  have v := Builds.binT .div (Builds.binT .minus (Builds.binT .plus x y) u) y
  have s := h.size.mono (Nat.le_add_right w t)
  have l : Expr.Small (room w t) (expr t p) :=
    ⟨⟨⟨⟨⟨WL.natBit (Nat.le_add_left t w),s 0⟩,s 3⟩,s 1,s 2⟩,WL.oneBit⟩,s 1,s 2⟩
  have z : (expr t p).ops ≤ Key.K 4 := by simp [expr,Expr.ops,Key.K]
  have b : Runs code (ticks W) (fresh 4) e [] (fresh 4) (store e (record W (expr t p).value)) [] :=
    commit v l z
  have c := Expr.valBits l
  rw [numerical] at b c
  exact ⟨⟨fits_bits (c.mono (by unfold Expr.width;gcongr)),p.positive t⟩,by
    simpa only [store,e,List.append_nil] using! b []⟩
end Model
end GraphRegularity.Gate.Trial.Handoff
