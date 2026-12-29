prelude
import Pieces55
namespace Pack55
open Prose51
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38 ClusterLaw
variable {u x N t D B W f q b A ρ : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

def finalLaw (G input K : List (LocalGraph.E N)) (q W B u D : Nat)
    (js : List J) (ts : J → List (Fin N)) :=
  let I := chosen js ts W B
  let draws := graphDraw (order ts) (fun _ => floorLoad W B) (fun i => 6*order ts i) I (LocalGraph.bits N)
  draws.map (fun g => unite input K (I.flatMap (outputs G (vert ts) I W B (span D u) q g)))

theorem oneShot (z : Scale N t (threshold N B D) u x)
    (hn : 0<N) (pb : 0<B) (pd : 0<D)
    (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (r : Residual G input K W B u D)
    (pad : Padded G js ts q) (diam : Short G ts js (D*u))
    (qn : q≤N) (pq : 0<q) (hq : q≤3*u*(x+1)^7)
    (budget : K.length + allowance q N W B u D ≤ N*f*b*factor N B D ρ) :
    risk (finalLaw G input K q W B u D js ts) (fun Y => Rounding.result id input Y f
      ((480*D*t^22)^(42*t)) (N*f*b*Prose51.factor N B D ρ)) ((chosen js ts W B).length*2) (N^5) := by
  obtain ⟨pw,top,low,high,hops⟩ := weight z pb pf fn lw up
  have pu : 0<u := by have := z.two;omega
  have dx := z.large
  have pdm : Short G ts (chosen js ts W B) (D*u) :=
    fun j m => diam j (List.mem_filter.mp m).1
  have wide : 0<span D u := Nat.mul_pos (Nat.pow_pos pu) (Nat.mul_pos pd pu)
  have s := setup pad r.ex wide r.loop pw pb pdm LocalGraph.mem (LocalGraph.size N) r.nd r.live hn pq
  have win := windows pad LocalGraph.mem (LocalGraph.size N) low high hops
  have hq' : q≤3*u*(x+1)^3*(x+1)^4 := by
    rw [Nat.mul_assoc,←Nat.pow_add];exact hq
  have ratioOK := Select49.ratio pw pb (by omega : 0<x) lw hq' (gate z hn pw top)
  have pos : 0<2*q*fee N W B (span D u) :=
    Nat.mul_pos (Nat.mul_pos (by decide) pq) s.hc
  have pc : 0<round (2*q*fee N W B (span D u)) := by unfold round;omega
  have pj := costPos N (2*(3*u))
  let I := chosen js ts W B
  have gr : risk (graphDraw (order ts) (fun _ => floorLoad W B) (fun i => 6*order ts i) I (LocalGraph.bits N))
      (allReady I (floorLoad W B) 60 (2*(3*u))) (I.length*2) (N^5) :=
    together (ok:=fun _=> Ready (floorLoad W B) 60 (2*(3*u))) fun i hi =>
      Bits46.graph_ok (win i hi) s.hk
  unfold finalLaw
  refine Duo47.map_risk gr ?_
  intro g hg
  have good := linked r.nd r.ex pw wide pq qn (Select49.ceil pb pw (Nat.le_mul_of_pos_left W pb))
    s.geo s.inj (fun i hi => (win i hi).order) g hg
  have h := Duo47.stretch (t:=u) s.geo good.1 LocalGraph.mem r.start r.split (fun _ _ e => e)
    (by omega : 1<x+1) (by rw [LocalGraph.size];exact Nat.le_of_lt z.high)
    ratioOK pf (Nat.mul_pos pc pj) (Nat.mul_pos (by omega : 0<80*(2*(3*u))) wide)
  rw [LocalGraph.size] at h
  refine ⟨h.1,⟨h.2.1.1,?_⟩,Nat.le_trans h.2.2 budget⟩
  intro F nd hk i j l walk
  obtain ⟨path,trail,len,sub⟩ := h.2.1.2 F nd hk i j l walk
  exact ⟨path,trail,Nat.le_trans len (Nat.mul_le_mul_left _ (stretch z.two z.le pd)),sub⟩
end Pack55

