prelude
import Gate49
namespace Select49
open JointCover Coordinate Event38 Duo47 Corrected Branch38
variable {J : Type} [DecidableEq J] {r x N q A : Nat}
  {G K input : List (LocalGraph.E N)} {js : List J} {ts : J → List (Fin N)}

theorem uniform (s : Gap48.Scale r x N) (pad : Padded G js ts q)
    (ex : Expands G (x^10) 12 (4^20) N.log2)
    (loop : ∀ e ∈ G, e.1≠e.2)
    (diam : Short G ts (chosen js ts (x^10) N.log2) 12)
    (nd : G.Nodup) (mg : 0<G.length) (pq : 0<q) (hq : q ≤ 20*x^4)
    (ndI : input.Nodup) (sp : Host.Split input K G)
    {sol : Solvers (order ts) (Fin N) (LocalGraph.E N)}
    (ok : Contract id (vert ts) G (chosen js ts (x^10) N.log2) Gap48.H
      (fee N (x^10) N.log2 Gap48.H) q (floorLoad (x^10) N.log2) N A sol) :
    let U := floorLoad (x^10) N.log2
    let I := chosen js ts (x^10) N.log2
    let draws := run id (vert ts) G I Gap48.H (fee N (x^10) N.log2 Gap48.H)
      q (LocalGraph.bits N) U (fun _ => U) (fun i => 6*order ts i) sol
    risk (draws.map fun H => unite input K (I.flatMap H))
      (fun Y => Rounding.result id input Y 1 ((1440*Gap48.H)^162)
        (K.length + N*(q*U)*Gap48.H)) (loss I.length A) (N^5) := by
  have bn : 0<N.log2 := by rw [s.logs.1];have := s.large;omega
  have lo := base s
  have low := Nat.le_trans (Nat.le_trans (Nat.le_trans (by decide : 36≤2^100) s.big)
    (Nat.le_self_pow (by decide : 9≠0) x)) lo
  have top : N ≤ (x^9)^9 := by
    rw [s.size,←Nat.pow_mul];exact Nat.pow_le_pow_right s.pos (by decide)
  have pow : N ≤ (x+1)^(20*4) := by rw [s.size];exact Nat.pow_le_pow_left (Nat.le_succ _) _
  exact repair pad ex (by decide) loop (Nat.pow_pos s.pos) bn diam
    LocalGraph.mem (LocalGraph.size _) nd mg (by rw [s.size];exact Nat.pow_pos s.pos)
    pq low (Nat.le_trans s.floor lo) (Nat.le_trans top (Nat.pow_le_pow_left lo 9))
    (by decide) ndI sp s.pos pow (Nat.le_refl 1) (by simp)
    (Nat.le_trans hq (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 4)))
    (gate s) ok
end Select49
