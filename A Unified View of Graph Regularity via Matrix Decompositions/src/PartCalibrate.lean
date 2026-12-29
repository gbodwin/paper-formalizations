import PartSeed
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
open Calib
abbrev Request := ℕ × ℕ × Store × Store × Store × Bool
def pick : Box (ℕ × Store × Store × Store × ℕ) Request :=
  Box.route ({
    S := Calib.State
    start := fun (n,k,t,m) => .pick n k t (Gate.start m 1 2)
    step := Calib.step
    out := fun
      | .done n k t m z => some (n,k,t,m,z)
      | _ => none } : Box (ℕ × ℕ × Store × Store) (ℕ × ℕ × Store × Store × Bool))
      (fun (n,m,d,t,k) => ((n,k,t,m),d)) (fun (n,k,t,m,z) d => (n,k,t,m,d,z))
def pickTime (n b : ℕ) :=
  let w := Calib.width n b
  elapsed w 1 2+(Calib.bill n b+(elapsed w 2 0+1+1)+1)
theorem pickT [NeZero n] (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) (k : ℕ) :
    let w := Calib.width n b
    let t := Calib.tableE b ε
    let z := record w 0
    pick.Runs (pickTime n b) (n,memory w (Calib.input A C ε),z,t,k)
      (n,k,t,memory w (seed A (delta A C ε)),z,decide (η A C ε ≤ 0)) := by
  intro w t z
  have d := (initial A ε hc).lift (g:=Calib.step) (.pick n k t)
    (by intro x y h; simp only [Calib.step,h])
  have g := (build h hc he).lift (g:=Calib.step) (.setup k t)
    (by intro x y h; simp only [Calib.step,h])
  have j := (finalTest h hc he).lift (g:=Calib.step) (.test n k t)
    (by intro x y h; simp only [Calib.step,h])
  have u := d.trans (.cons rfl (g.trans (.cons rfl (j.trans (.one rfl)))))
  unfold pick
  apply Box.wiring _ _ _ z (a:=(n,k,t,memory w (Calib.input A C ε)))
    (b:=(n,k,t,memory w (seed A (delta A C ε)),decide (η A C ε ≤ 0)))
    ⟨_,u,rfl,rfl⟩ <;> rfl
end GraphRegularity.Gate.Trial.Partition
