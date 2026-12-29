import Spanning.ScalePoly
import Spanning.StageMain
import Spanning.OutComplete
import Spanning.PolyCost

namespace Spanning.Scales
open Shuffle

theorem height_poly : Poly height := logarithm.add logarithm

theorem effort_poly {j w : ℕ → ℕ} (hj : Poly j) (hw : Poly w) :
    Poly (fun n => effort (j n) (w n)) :=
  let b := (constant 7).mul hw
  (b.add (constant 12)).add (hj.mul (b.add (constant 11)))

theorem size_poly : Poly Scan.coefficient :=
  let j := (constant 100).mul logarithm
  let q := ((constant 1).add ((constant 30).mul j)).add ((constant 600).mul (j.power 2))
  (constant 4).add ((logarithm.add (constant 1)).mul q)

theorem general_poly : Poly (fun n => Stage.multiplier (Nat.clog 2 n)) := by
  have j := (constant 100).mul logarithm
  have l := logarithm.add (constant 1)
  have scan := (l.mul (((constant 16).mul j).add ((constant 4).mul j))).add (constant 1)
  have b := (constant 2).mul j
  have p := (((b.add (constant 1)).add scan).mul ((effort_poly j logarithm).add (constant 16)))
  have a := ((constant 25).mul height_poly).add (constant 37)
  have c := b.mul (((constant 60).mul height_poly).add (constant 73))
  have d := ((a.add c).add (constant 11)).add ((constant 45).mul b)
  have e := ((d.add (constant 70)).add (constant 29)).add ((constant 33).mul scan)
  have fee := ((p.add (constant 24)).add (constant 6)).add e
  exact (((constant 43).add (l.mul (constant 34))).add (constant 9)).add
    (l.mul (fee.add (constant 14)))

theorem query_poly : Poly (fun n => (Nat.clog 2 n+1)*(20*height n+45)+7+2) :=
  (((logarithm.add (constant 1)).mul (((constant 20).mul height_poly).add (constant 45))).add
    (constant 7)).add (constant 2)

theorem rate_poly (c C : ℕ) : Poly (fun n => Out.rate n c C) := by
  have r := (logarithm.mul (constant 94)).add (constant 1)
  have t := (logarithm.mul (constant 100)).add (constant 7)
  have s := (constant 120).add ((constant 60).mul height_poly)
  have g := r.mul (((effort_poly t logarithm).add (constant 55)).add (s.add (constant 6)))
  have b := (((constant 48).mul r).add (constant 16)).add (logarithm.mul (constant 40))
  exact ((((constant c).mul logarithm).add (constant (4*C))).mul g).add (b.add (constant 6))

theorem regular_poly (C : ℕ) : Poly (fun n => Price.overhead C (Nat.clog 2 n)) := by
  have k := (constant (100*C)).mul logarithm
  have f := effort_poly ((constant 25).mul logarithm)
    (logarithm.add (constant (Nat.clog 2 C)))
  have z := (k.add (constant 1)).mul (f.add (constant 16))
  have a := (constant 68).add ((constant 33).mul
    (((constant (426*C^2)).mul logarithm).add k))
  have h := ((constant 25).mul height_poly).add (constant 37)
  have b := k.mul (((constant 60).mul height_poly).add (constant 73))
  exact ((z.add (constant 12)).add (constant 5)).add (a.add ((h.add b).add (constant 11)))

end Spanning.Scales
