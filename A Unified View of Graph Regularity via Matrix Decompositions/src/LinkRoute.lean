import LinkTarget
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open GraphRegularity.Gate.Balanced
abbrev Job := ℕ × ℕ × ℕ × Store × Rows × Tape
abbrev Answer := Tape × Bool × Tape
abbrev Debris := ℕ × Store × Rows × Answer
def route (m b : Bool) : Box Job Debris where
  S := Balanced.Launch.State
  start x := .drain x.1 x.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.2.2.2.1
  step := Balanced.Launch.step m b
  out
    | .run (.run (.scan q s d (.done g y t))) => some (q,s,d,g,y,t)
    | _ => none
def routeCost (n r B D : ℕ) :=
  let W := Key.width n B
  W+1+(Buffer.time n W+((n+3)*(W+1)+1+1))+Route.time n r B D
def answer (m : Bool) (g : Fin n → Fin n → Bool) (T : Finset (Fin n)) : Answer :=
  (Key.Finish.graph g, halves m n T.card,Gate.mask (Key.vs n) T)
theorem routeT [NeZero n] {B D : ℕ} {v : DistQ n} (C : Fin r → Cut (Fin n))
    (m b : Bool) (h : Key.Input B D v) (g : Fin n → Fin n → Bool) :
    let W := Key.width n B
    let T := Key.Finish.victor m b g (TableRun.build v C D (tree n)).1
    (route m b).Runs (routeCost n r B D)
      (n,r,W,Buffer.buf W D v,Key.fields C,Key.Finish.graph g)
      (r*2,Key.mem B v D,Key.fields C,answer m g T) := by
  intro W T
  let d := Key.fields C
  let a := Key.Finish.graph g
  have u := Balanced.Launch.drain m b n r W d a (Buffer.buf W D v)
  have v' := (Buffer.write h).lift (g:=Balanced.Launch.step m b) (Balanced.Launch.State.write r d a)
    (by intro i t e;simp only [Balanced.Launch.step,e])
  have z := Balanced.Launch.wipe m b n r d a (Buffer.buf W D v) (Key.mem B v D)
  have e : (Buffer.data D v).length = n+3 := by simp [Buffer.data,Addr.row]
  rw [Buffer.buf,table_length,e] at z
  have t := (Within.fromRun (Route.run C m b h g)).lift
    (g:=Balanced.Launch.step m b) Balanced.Launch.State.run (by intro i j f;simp only [Balanced.Launch.step,f,Option.map_some])
  exact ⟨_,(u.trans (v'.trans (.cons rfl z))).trans t,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Handoff
