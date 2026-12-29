prelude
import Schedule49
namespace Select49
open JointCover Coordinate Event38 Duo47 Corrected Branch38
variable {J V : Type} [DecidableEq V] [DecidableEq J] {G K input : List (V × V)}
  {js : List J} {ts : J → List V} {W h s q B N t x f r u A : Nat} {nodes : List V}

theorem repair (pad : Padded G js ts q) (ex : Expands G W h s B) (wide : 0<s*h)
    (loop : ∀ e ∈ G, e.1≠e.2) (pw : 0<W) (pb : 0<B)
    (diam : Short G ts (chosen js ts W B) h)
    (hv : ∀ z, z ∈ nodes) (num : nodes.length=N)
    (nd : G.Nodup) (mg : 0<G.length) (hn : 0<N) (pq : 0<q)
    (low : 36 ≤ floorLoad W B) (high : 216*Sharp.floorDeg Sharp.K N ≤ floorLoad W B)
    (hops : N ≤ (floorLoad W B)^u) (pu : 0<u)
    (ndI : input.Nodup) (sp : Host.Split input K G)
    (hx : 0<x) (size : N ≤ (x+1)^(20*t)) (hf : 1≤f)
    (hw : f*x^10 ≤ W) (hq : q ≤ r*(x+1)^4)
    (limit : 96*(B*60)*r*(fee N W B (s*h))*cost N (2*u) ≤ x^5)
    {sol : Solvers (order ts) V (V × V)}
    (ok : Contract id (vert ts) G (chosen js ts W B) (s*h)
      (fee N W B (s*h)) q (floorLoad W B) N A sol) :
    let U := floorLoad W B
    let I := chosen js ts W B
    let draws := run id (vert ts) G I (s*h) (fee N W B (s*h)) q (LocalGraph.bits N)
      U (fun _ => U) (fun i => 6*order ts i) sol
    risk (draws.map fun H => unite input K (I.flatMap H))
      (fun Y => Rounding.result id input Y f ((80*(2*u)*(s*h))^(40*t+2))
        (K.length + N*(q*U)*(s*h))) (loss I.length A) (N^5) := by
  have z := setup pad ex wide loop pw pb diam hv num nd mg hn pq
  have hc : 0 < 2*q*fee N W B (s*h) := Nat.mul_pos (Nat.mul_pos (by decide) pq) z.hc
  have hc' : 0 < round (2*q*fee N W B (s*h)) := by unfold round;omega
  have hJ : 0 < cost N (2*u) := by
    unfold cost WalkMix.costLimit WalkMix.allowance LocalGraph.cap LocalGraph.bits
    omega
  have a := fdspanner (P:=fun _ => floorLoad W B) (Q:=fun i => 6*order ts i) z ok
    (windows pad hv num low high hops) hv ndI sp (fun _ _ e => e)
    (by omega : 1<x+1) (Nat.le_trans (Nat.le_of_eq num) size)
    (ratio pw pb hx hw hq limit) hf (Nat.mul_pos hc' hJ)
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) pu)) wide)
  rw [num] at a
  exact a
end Select49
