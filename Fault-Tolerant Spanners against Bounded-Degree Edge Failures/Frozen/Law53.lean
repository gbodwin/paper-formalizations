prelude
import Cover53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q β : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

def attempt (input K G : List (LocalGraph.E N)) (js : List J) (ts : J → List (Fin N))
    (D u W : Nat) : List (Sum (List (LocalGraph.E N)) (List (LocalGraph.E N))) :=
  let I := chosen js ts W 1
  match missing G I ts with
  | some e => [.inl (star G e.1)]
  | none => (graphDraw (order ts) (fun _ => floorLoad W 1) (fun i => 6*order ts i) I
      (LocalGraph.bits N)).map (emit input K G I ts D u)

theorem law (z : Scale N t (threshold N 1 D) u x)
    (hn : 0<N) (pd : 0<D) (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (book : Book id input G K (LocalGraph.vs N) (D*u) (20*u) (x+1) (limit N u x*W))
    (nd : input.Nodup) (ng : G.Nodup) (loop : ∀ e ∈ G, e.1≠e.2)
    (pad : Padded G js ts q) (diam : Short G ts js (D*u))
    (pq : 0<q) (hq : q≤limit N u x) :
    risk (attempt input K G js ts D u W) (Step input G f t D u x W) (N*N*2) (N^5) := by
  obtain ⟨pw,_,low,high,hops⟩ := weight z (by decide) pf fn lw up
  unfold attempt
  dsimp only
  split
  next e h => exact sure (cut z pd pw ng loop pad pq hq h)
  next h =>
    let I := chosen js ts W 1
    have ok := good h
    have ge := Repair52.geo pad ok (fun i hi => diam i (List.mem_filter.mp hi).1)
    have g := orders ge LocalGraph.mem
    rw [LocalGraph.size] at g
    have cnt : I.length≤N*N := by
      apply Nat.le_trans _ (Nat.le_trans g (Nat.mul_le_mul_left N
        (Nat.le_trans hq (Nat.min_le_left _ _))))
      change I.length ≤ mass I _
      rw [←Nat.mul_one I.length,←mconst]
      apply mono
      intro i m
      exact Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp m).2)
    have win := windows pad LocalGraph.mem (LocalGraph.size N) low high hops
    have gr : risk (graphDraw (order ts) (fun _ => floorLoad W 1) (fun i => 6*order ts i) I
        (LocalGraph.bits N)) (allReady I (floorLoad W 1) 60 (2*(3*u))) (I.length*2) (N^5) :=
      together (ok := fun _ => Ready (floorLoad W 1) 60 (2*(3*u))) fun i hi =>
        Bits46.graph_ok (win i hi)
          (Nat.le_trans (Nat.pow_le_pow_right hn (by decide : 5≤8)) (Nat.le_of_lt (LocalGraph.power N)))
    exact map_risk (weaken gr (Nat.mul_le_mul_right _ cnt))
      (accept z hn pd pf fn lw up book nd ng pad diam pq hq ok)
end Repair52
