prelude
import Price51
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38
variable {u x N t D B W f q A : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

def reach (u D : Nat) := (80*(2*(3*u))*span D u)^(40*u+2)
def allowance (q N W B u D : Nat) := N*(q*floorLoad W B)*span D u

def Certified (G input K : List (LocalGraph.E N)) (f q W B u D : Nat)
    (js : List J) (ts : J → List (Fin N)) :=
    let U := floorLoad W B
    let I := chosen js ts W B
    let c := fee N W B (span D u)
    ∀ A (sol : Solvers (order ts) (Fin N) (LocalGraph.E N)),
      Contract id (vert ts) G I (span D u) c q U N A sol →
      let draws := run id (vert ts) G I (span D u) c q (LocalGraph.bits N)
        U (fun _ => U) (fun i => 6*order ts i) sol
      risk (draws.map fun H => unite input K (I.flatMap H))
        (fun Y => Rounding.result id input Y f (reach u D)
          (K.length + allowance q N W B u D)) (loss I.length A) (N^5)

structure Residual (G input K : List (LocalGraph.E N)) (W B u D : Nat) : Prop where
  ex : Expands G W (D*u) (u^20) B
  loop : ∀ e ∈ G, e.1≠e.2
  nd : G.Nodup
  live : 0<G.length
  start : input.Nodup
  split : Host.Split input K G

theorem calibrate (z : Scale N t (threshold N B D) u x)
    (hn : 0<N) (pb : 0<B) (pd : 0<D)
    (pf : 1≤f) (fn : f≤N) (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (r : Residual G input K W B u D)
    (pad : Padded G js ts q) (diam : Short G ts js (D*u))
    (pq : 0<q) (hq : q≤3*u*(x+1)^7) :
    Certified G input K f q W B u D js ts := by
  obtain ⟨pw,top,low,high,hops⟩ := weight z pb pf fn lw up
  have pu : 0<u := by have := z.two;omega
  have dx := z.large
  have pdm : Short G ts (chosen js ts W B) (D*u) :=
    fun j m => diam j (List.mem_filter.mp m).1
  have hq' : q≤3*u*(x+1)^3*(x+1)^4 := by
    rw [Nat.mul_assoc,←Nat.pow_add];exact hq
  intro A sol ok
  exact Select49.repair pad r.ex (Nat.mul_pos (Nat.pow_pos pu) (Nat.mul_pos pd pu))
    r.loop pw pb pdm LocalGraph.mem (LocalGraph.size _) r.nd r.live hn pq low high hops
    (by omega) r.start r.split (by omega) (Nat.le_of_lt z.high) pf lw hq' (gate z hn pw top) ok

theorem coverPrice (z : Scale N t (threshold N B D) u x)
    (hn : 0<N) (pb : 0<B) (pw : 0<W) (up : W≤f*(x+1)^10) (hq : q≤3*u*(x+1)^7) :
    allowance q N W B u D ≤ N*f*(x+1)^20*(3*L N*span D (L N)) := by
  have w := ceil pb pw (Nat.le_mul_of_pos_left W pb)
  have e : u≤L N := z.digits hn
  unfold allowance
  calc
    _ ≤ N*((3*L N*(x+1)^7)*(f*(x+1)^10))*span D (L N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_trans hq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e))) (Nat.le_trans w up)))
        (spanMono e)
    _ = N*f*(x+1)^(7+10)*(3*L N*span D (L N)) := by rw [Nat.pow_add];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
end Prose51
