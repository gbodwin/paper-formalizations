import LearnLoop
namespace GraphRegularity.Gate.LearnRun.Train
open Machine Addr Orbit Cost
variable {n j b : ℕ} [NeZero n]
def timer (n j : ℕ) :=
  let t := Expr.binary .plus (bound n j) (.lit 1)
  Expr.binary .plus (.binary .mul (.lit n) (.binary .mul t t)) (.lit 1)
def clock :=
  let t := bin .plus boundCode (Orbit.read 1)
  bin .plus (bin .mul (Orbit.read 2) (bin .mul t t)) (Orbit.read 1) ⋉ .save
def ticks (n w : ℕ) :=
  let t := binTime (boundTime w) (Orbit.cost w 1)
  binTime (binTime (Orbit.cost w 2) (binTime t t)) (Orbit.cost w 1)+saveTime w (adjOps n)+1
def start (n : ℕ) (h : Store) := Select.Count.sum (.go [clock] (fresh n) ⟨h,[],[]⟩ [])
def budget (n w k : ℕ) := ticks n w+(Key.per w+1+(w*(k+1+1)+1+1+1)+1)
theorem clockT (hn : n ≤ b) (hj : j ≤ b) (P : ℚ) :
    let w := precision n b
    let m := header w n j P
    Key.Good w (innerBudget n j) ∧ Within Addr.step (ticks n w) (.go [clock] (fresh n) ⟨m,[],[]⟩ [])
      (.go [] (fresh n) ⟨m,[],record w (innerBudget n j)⟩ []) := by
  intro w m
  let e := (⟨m,[],[]⟩ : Env)
  have g : e.mem = table w (fields n j P) := rfl
  have h := (loopReady n).toReady
  have u := readT h g (i:=1) (x:=1) rfl
  have d := Builds.binT .plus u u
  have a := readT h g (i:=2) (x:=n) rfl
  have c := Builds.binT .mul (Builds.binT .mul (Builds.binT .plus d d) a)
    (readT h g (i:=3) (x:=j) rfl)
  have t := Builds.binT .plus c u
  have f := Builds.binT .plus (Builds.binT .mul a (Builds.binT .mul t t)) u
  have x : Expr.Small b (bound n j) :=
    ⟨⟨⟨⟨WL.oneBit,WL.oneBit⟩,WL.oneBit,WL.oneBit⟩,WL.natBit hn⟩,WL.natBit hj⟩
  have z : Expr.Small b (timer n j) := ⟨⟨WL.natBit hn,⟨x,WL.oneBit⟩,x,WL.oneBit⟩,WL.oneBit⟩
  have l : (timer n j).ops ≤ adjOps n := by
    have pos := NeZero.ne n
    simp only [timer,bound,Expr.ops,adjOps,pairOps]
    omega
  have eq : (timer n j).value = (innerBudget n j:ℚ) := by
    norm_num [timer,bound,Expr.value,eval,innerBudget,pow_two]
  have v := commit f z l
  have a := Expr.valBits z
  rw [eq] at a
  refine ⟨⟨fits_bits (a.mono (by unfold Expr.width;gcongr)),by positivity⟩,?_⟩
  have r : Runs clock (ticks n w) (fresh n) e [] (fresh n) (store e (record w (timer n j).value)) [] := v
  rw [eq] at r
  simpa only [store,e,List.append_nil] using! r []
theorem count (hn : n ≤ b) (hj : j ≤ b) (P : ℚ) :
    let w := precision n b
    let m := header w n j P
    Within Select.count (budget n w (innerBudget n j)) (start n m) (.done n m (innerBudget n j)) := by
  intro w m
  obtain ⟨g,h⟩ := clockT hn hj P
  have a := h.lift (g:=Select.count) Select.Count.sum (by intro i t e;simp only [Select.count,e])
  have v := (Key.convert [(innerBudget n j:ℚ)] (w:=w) (by simpa using g) []).lift
    (g:=Select.count) (.div n m) (by intro i t e;simp only [Select.count,e])
  have ok := Key.small g
  simp only [List.length_singleton,one_mul,Key.packed,List.flatMap_singleton,List.append_nil,
    Nat.floor_natCast] at v ok
  rw [show table w [(innerBudget n j:ℚ)] = record w (innerBudget n j) by simp [table]] at v
  have l := (Select.convert ok).lift (g:=Select.count) (.parse n m) (by intro i t e;simp only [Select.count,e])
  exact a.trans (.cons rfl ((Within.exactT v).trans (.cons rfl (l.trans (.one rfl)))))
end GraphRegularity.Gate.LearnRun.Train
