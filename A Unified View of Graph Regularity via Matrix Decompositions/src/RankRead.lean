import RankKey
namespace GraphRegularity.Gate.Rank
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w : ℕ} {A : QMat n} {d : Fin n → ℕ} {C D : Pair n} {e : Env}
def data (A : QMat n) (d : Fin n → ℕ) : Data n := ⟨A,costsQ d,0,0⟩
def off (z : Reg) (right : Bool) : Cmd :=
  if right then .add .size .ptr ⋉ .add z .ptr else .add z .ptr
def pick (C : Pair n) (right : Bool) := if right then C.2 else C.1
def ask (z : Reg) (right : Bool) (a : Cmd) := off z right ⋉ .branch a zero
theorem askT {r : Bank} {i : Fin n} {z : Reg} {k : ℕ} {a : Cmd} {x : Expr}
    (h : Ready n r) (hi : Ref r z i) (hg : e.grid = Level.encode C)
    (p : Builds r e w a k x) (q : Builds r e w zero k (.lit 0)) (right : Bool) :
    Builds r e w (ask z right a) (testTime n k) (if pick C right i then x else .lit 0) := by
  have l := plus r z hi.ok
  rw [hi.val] at l
  cases right with
  | false =>
    have t : At e.grid i.val (some (C.1 i)) := by
      simp only [hg,At,Level.encode,Gate.row,List.map_append]
      rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp)]
      simp
    exact bitT h l t (by omega) (by unfold addCost;omega) p q
  | true =>
    have t : At e.grid (n+i.val) (some (C.2 i)) := by
      simp only [hg,At,Level.encode,Gate.row,List.map_append]
      rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
      simp
    have v := (plus r .size (by decide)).seq l
    rw [h.hn] at v
    exact bitT h v t (by omega) (by unfold addCost;omega) p q

def num := Addr.total .i zero (Addr.total .j zero (ask .i false (ask .j true (getM .i .j))))
theorem readNum (hm : e.mem = memory w (data A d)) (hg : e.grid = Level.encode C) :
    Builds (fresh n) e w num (cutTime n w) (WS.numE A C) := by
  apply doubleT (loopReady n) (d:=data A d) hm
  intro t i j h f g _
  have z := zeroT h (d:=data A d) hm
  have m := matrixT h (d:=data A d) hm f g
  have u := askT h f hg (askT h g hg m z true) (z.mono (by unfold testTime;omega)) false
  cases h₁ : C.1 i <;> cases h₂ : C.2 j <;>
    simpa only [pick,SelectorRun.atom,data,inside,h₁,h₂,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,↓reduceIte] using u

def vol (right : Bool) := Addr.total .i zero (ask .i right (getV 0 .i))
def volTime (n w : ℕ) := sumTime n (cap n w) (testTime n (cap n w))
theorem readVol (hm : e.mem = memory w (data A d)) (hg : e.grid = Level.encode C) (right : Bool) :
    Builds (fresh n) e w (vol right) (volTime n w) (side d (pick C right)) := by
  have a := (loopReady n).toReady
  apply totalT .i a.hn (by decide) rfl (zeroT a (d:=data A d) hm)
  intro i
  have r := a.set .i i.val (by decide) (by decide) (by decide)
  have f : Ref (put (fresh n) .i i.val) .i i := ⟨by simp [put],by decide,by decide⟩
  have p := vectorT r (d:=data A d) hm (t:=0) (v:=costsQ d) rfl (by decide) f
  have t := askT r f hg p (zeroT r (d:=data A d) hm) right
  cases h : pick C right i <;> simpa [h] using t
end GraphRegularity.Gate.Rank
