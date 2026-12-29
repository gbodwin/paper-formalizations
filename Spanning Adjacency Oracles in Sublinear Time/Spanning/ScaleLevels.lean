import Spanning.ScalePoly
import Spanning.LevelNumerical

namespace Spanning.Levels
open Scales Limb

def preparationFactor (k j : ℕ) := 1+(j+1)*(productCost (k+1)+8)+18+12*(j+1)

def timeFactor (n k j : ℕ) :=
  (k+1)*(2+4*j)*(priceFactor n j+(260+50*height n)) + preparationFactor k j

def edgeFactor (k j : ℕ) := k+1+(48+24*j)

theorem factors_poly {k : ℕ → ℕ} (a : Poly k) :
    Poly (fun n => timeFactor n (k n) (Nat.clog 2 n*100)) ∧
    Poly (fun n => edgeFactor (k n) (Nat.clog 2 n*100)) := by
  have j := logarithm.mul (constant 100)
  have r := a.add (constant 1)
  have d := r.add (constant 1)
  have z := ((constant 7).mul d).mul d
  have w := (z.add ((constant 20).mul d)).add (constant 3)
  have pc := (((constant 2).mul w).add ((constant 10).mul (r.add (constant 2)))).add
    (constant 12)
  have h := j.add (constant 1)
  have t := (((constant 1).add (h.mul (pc.add (constant 8)))).add (constant 18)).add
    ((constant 12).mul h)
  have b := (constant 7).mul j
  have e := (b.add (constant 12)).add (j.mul (b.add (constant 11)))
  have p := (e.add (constant 282)).add ((constant 36).mul logarithm)
  have q := (constant 260).add ((constant 50).mul (logarithm.add logarithm))
  have u := (constant 2).add ((constant 4).mul j)
  exact ⟨((r.mul u).mul (p.add q)).add t,r.add ((constant 48).add ((constant 24).mul j))⟩

end Spanning.Levels
