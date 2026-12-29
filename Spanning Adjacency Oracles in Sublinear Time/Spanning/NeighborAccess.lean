import Spanning.NeighborMass
import Spanning.ScalePoly

namespace Spanning.Neighbor
open Random Scales
variable {n : ℕ} {I : Input n} {v : Vertex n}

def cost (n : ℕ) :=
  let L := Nat.clog 2 n
  7*L+10+L*100*(7*L+11)

theorem cost_poly : Poly cost :=
  let b := (constant 7).mul logarithm
  (b.add (constant 10)).add ((logarithm.mul (constant 100)).mul (b.add (constant 11)))

theorem access (live : 0 < I.degree v) :
    let L := Nat.clog 2 n
    let j := L*100
    Poly cost ∧
    (∀ x : Rect j L, (draw I v x).steps ≤ cost n ∧
      ∀ u, (draw I v x).val = some u → key v u ∈ I.graph) ∧
    average (fun x : Rect j L => if (draw I v x).val = none then 1 else 0) ≤ 1/(n:ℚ)^100 := by
  intro L j
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) n
  refine ⟨cost_poly,fun x => ⟨(faithful ..).2,?_⟩,(timeout live large j).trans ?_⟩
  · intro u h
    rw [(faithful ..).1] at h
    obtain ⟨i,_,hit⟩ := Option.bind_eq_some_iff.mp h
    exact (I.exactList v u).mp (List.mem_of_getElem? hit)
  · have np : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
    have a : n^100 ≤ 2^j := by rw [show j = L*100 from rfl,pow_mul]; exact Nat.pow_le_pow_left large _
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
    exact_mod_cast a

end Spanning.Neighbor
