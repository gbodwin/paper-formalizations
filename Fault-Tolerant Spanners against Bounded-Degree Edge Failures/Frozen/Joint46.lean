prelude
import Costs46
namespace Bits46
open JointCover LocalGraph Branch38 Event38

variable {U F : Type} [DecidableEq U] [DecidableEq F] {n W a T L c N j k P Q B : Nat}
    {phys : F → U × U} {v : V n → U} {G : List F} {f : State n}
    {solve : State n → List (Answer n U F)}

def gate (W : Nat) (f : State n) :=
  let edges := graph f
  (vs n).all (fun x => decide (load id edges x ≤ W))

theorem gate_iff : gate W f = true ↔ Fits f W := by
  simp [gate,Fits]

def after (phys : F → U × U) (v : V n → U) (G : List F) (W L c k : Nat)
    (solve : State n → List (Answer n U F)) (f : State n) :=
  if gate W f then fallback (f,[]) (thenDraw (solve f) (pathLaw phys v G L c k f))
  else [(f,[])]

def runBits (phys : F → U × U) (v : V n → U) (G : List F) (W L c P Q k : Nat)
    (solve : State n → List (Answer n U F)) :=
  thenDraw (graphLaw n P Q k) (after phys v G W L c k solve)

theorem local_call (w : Event38.Window n N W a T P Q)
    (nd : G.Nodup) (mg : 0 < G.length) (inj : ∀ x y, v x = v y → x = y)
    (host : Feasible phys v G W L c) (hc : 0 < c) (hj : 400*j ≤ c)
    (hg : G.length*N^5 ≤ 2^j) (hk : N^5 ≤ 2^k)
    (sol : Solver phys v G W L c N B (N^5) solve) :
    risk (runBits phys v G W L c P Q k solve) (Complete phys v G W a T L c) (2+(B+2)) (N^5) := by
  apply joint (graph_ok w hk)
  · intro f _
    unfold after
    split
    · exact Event38.live .. 
    · exact Nat.zero_lt_succ _
  intro f _ h
  have valid := sol f h.high
  have pos := total (next := pathLaw phys v G L c k f) (fun _ => live ..) valid.1
  simp only [after,gate_iff.mpr h.high,↓reduceIte,fallback]
  simp only [Nat.ne_of_gt pos,↓reduceIte]
  exact joint valid (fun _ _ => live ..)
    (fun _ _ ok => paths_ok h ok nd mg (Nat.lt_of_lt_of_le w.pos w.order) inj host hc hj hg hk)

variable {I : Type} [DecidableEq I] {n' P' Q' : I → Nat} {js : List I}
    {v' : ∀ i, V (n' i) → U} {solves : ∀ i, State (n' i) → List (Answer (n' i) U F)}

theorem batch_calls (windows : ∀ i ∈ js, Event38.Window (n' i) N W a T (P' i) (Q' i))
    (nd : G.Nodup) (mg : 0 < G.length)
    (inj : ∀ i ∈ js, ∀ x y, v' i x = v' i y → x = y)
    (host : ∀ i ∈ js, Feasible phys (v' i) G W L c)
    (hc : 0 < c) (hj : 400*j ≤ c) (hg : G.length*N^5 ≤ 2^j) (hk : N^5 ≤ 2^k)
    (sol : ∀ i ∈ js, Solver phys (v' i) G W L c N B (N^5) (solves i)) :
    risk (product (X := fun i => State (n' i) × List F) (fun _ => (fun _ => false,[]))
      (fun i => runBits phys (v' i) G W L c (P' i) (Q' i) k (solves i)) js)
      (fun s => ∀ i ∈ js, Complete phys (v' i) G W a T L c (s i))
      (js.length*(2+(B+2))) (N^5) :=
  together (ok := fun i => Complete phys (v' i) G W a T L c)
    fun i hi => local_call (windows i hi) nd mg (inj i hi) (host i hi) hc hj hg hk (sol i hi)
end Bits46
