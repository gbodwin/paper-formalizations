import LaunchControl
namespace GraphRegularity.Gate.Launch
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} [NeZero n] {U : ℕ} {q : OracleQ n}
def cost (n b : ℕ) :=
  let w := Calib.width n b
  price n w+(ticks n w 0+((7*(w+1)+1)+(n+1)+1)+1)
def beginWith (α : Type) (n : ℕ) (h t m : Store) := State.setup (α:=α) t (start n h m)
theorem prepare (o : Weak.Port α) (A : MatrixQ n) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let m := memory w (Calib.input A C ε)
    let t := Calib.tableE b ε
    let h := header w n C ε
    let a := Occ.Stack.encodePart (Occ.first (Fin n))
    Within (step o) (cost n b) (beginWith α n h t (mcode w A))
      (.run (GraphOut.launch α n a (record w 0) m t a)) := by
  intro w m t h a
  have l := (assemble A hc he).lift (g:=step o) (.setup t)
    (by intro i j e;simp only [step,e])
  have z := readT (loopReady n).toReady (C:=C) (ε:=ε) (i:=0) (x:=0) (b:=b)
    rfl (by rw [Rat.cast_zero];exact Bits.zero) [] []
  rw [List.append_nil] at z
  have u := z.lift (g:=step o) (.score t m) (by intro i j e;simp only [step,e])
  have v := eraseT o n t m (record w 0) h
  rw [show h.length = 7*(w+1) by simp only [h,header,table_length,fields,List.length_cons,List.length_nil]] at v
  have g := masksT o n 0 t m (record w 0) [none] [none]
  dsimp only at g
  rw [← encode] at g
  exact l.trans (.cons rfl (u.trans (.cons rfl (v.trans g))))

def budget (n b U : ℕ) := cost n b + GraphOut.budget n b U
theorem machine (ho : Weak.Interface o q (Calib.bits n b) U) (ha : WL.Sized b A)
    (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let Y := Occ.literal (Equiv.refl _) q U A true C ε
    ∃ f z m g, (Trace.advance (step o))^[budget n b U]
      (beginWith α n (header w n C ε) (Calib.tableE b ε) (mcode w A)) =
      .run (.done n f (GraphOut.labels f Y.partition) (GraphOut.tables w Y) z m g) := by
  intro w Y
  obtain ⟨f,z,m,g,h⟩ := GraphOut.machine o ho ha hc he
  have t := (Within.fromRun h).lift (g:=step o) State.run
    (by intro i j e;simp only [step,e,Option.map_some])
  exact ⟨f,z,m,g,((prepare o A hc he).trans t).run rfl⟩

theorem tariff (n b U : ℕ) : budget n b U = budget n b 0 + n*(n*n*U) := by
  unfold budget GraphOut.budget Calib.Route.budget
  ring
end GraphRegularity.Gate.Launch
