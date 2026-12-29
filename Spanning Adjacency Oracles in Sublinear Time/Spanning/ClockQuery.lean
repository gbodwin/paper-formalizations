import Spanning.ClockStop
import Spanning.LocalOracle

namespace Spanning.Memory.CPU
open Sampling Sampling.Machine Random
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K]

def lookupCost (n : ℕ) := RAM.setup.length+(RAM.route (height n)).length+3

theorem lookup_eq (n : ℕ) : lookupCost n = 5*height n+11 := by
  rw [lookupCost,RAM.route_length,show RAM.setup.length = 7 from rfl]
  omega

/-- Stateless query with the same supplied random tape for every pair. -/
def invoke (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) (u v : Vertex n) :=
  let y := limited hn L R a I
  match y.1 with
  | none => (false,y.2+1)
  | some x => (RAM.ordinaryAnswer x.code I u v,y.2+1+lookupCost n)

def queryLimit (n L R : ℕ) := 4*allowance n L R+5*height n+15

theorem always_fast (hn : 2 ≤ n) (a : Port.Tape n L R) (I : Input n) (u v : Vertex n) :
    (invoke hn L R a I u v).2 ≤ queryLimit n L R := by
  have c := limited_cost hn a I
  simp only [invoke,queryLimit,lookup_eq]
  cases (limited hn L R a I).1 <;> dsimp only <;> omega

def Consistent (hn : 2 ≤ n) (ε : K) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) :=
  ∃ G, Spans I.graph G ∧ (G.card : K) ≤ (1+ε)*n ∧
    ∀ u v, ((invoke hn L R a I u v).1 = true ↔ key u v ∈ G) ∧
      (invoke hn L R a I u v).1 = ((Port.localTree hn L R a u v).run I).1

theorem consistent_of_success (hn : 2 ≤ n) (lp : 0 < L) (large : n ≤ 2^L)
    (a : Port.Tape n L R) (I : Input n) (ε : K)
    (ok : Meter.success I ε (allowance n L R) (preprocess hn L R a I)) :
    Consistent hn ε L R a I := by
  obtain ⟨⟨x,G,e,s,c,all,_⟩,bound,_⟩ := ok
  have good := (no_timeout hn a I bound).trans e
  have pe := (same_result hn lp large a I).symm.trans e
  refine ⟨G,s,c,fun u v => ?_⟩
  simp only [invoke,good,Port.localTree,askPair_eq u v I _ pe]
  exact ⟨all u v,RAM.ordinaryAnswer_eq ..⟩

end Spanning.Memory.CPU
