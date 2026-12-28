import RestorableShortestPaths.LocalClock
import RestorableShortestPaths.SeedCoins
import RestorableShortestPaths.ConditionalFailure

/-! # High-probability simulation from private fair coins

The only random inputs are independent bits at physical vertices. The
joint failure event includes partition failures and port overload. The
simulated local outputs use clocks computed from received messages.
-/

namespace RestorableShortestPaths.Schedule.Private

open Padding.Flood (Ports)
open Padding.Execution (amps Coins Agree)
variable {n m N k d Q w c : Nat} [NeZero n] [Fact N.Prime] {S P : Type*}

abbrev copiesPer (n c : Nat) := 2*amps n (c+1)
abbrev layerCount (n c : Nat) := 16*amps n (c+1)
instance (n c : Nat) : NeZero (copiesPer n c) := ⟨by unfold copiesPer amps;positivity⟩

abbrev Draw (n k w c : Nat) :=
  Coins n (amps n (c+1)) × SeedBits (layerCount n c*n) k w

def launch (A : Ports n) (id : Fin m → Fin N) (d Q : Nat) (raw : Draw n k w c) :=
  localTime (h := copiesPer n c) A (2*d+1) (Padding.Execution.decode raw.1)
    (seedTape raw.2) Q id

theorem simulation {G : Graph (Fin n)} (A : Ports n)
    (hA : ∀ v u, u ∈ A v ↔ G.adj v u) (hn : 2 ≤ n)
    (B : BlackBox.Program n m S P) (id : Fin m → Fin N) (hid : Function.Injective id)
    (hc : ∀ u v, u ∈ A v → 16*(∑ i, (trace B A d u v i).card) ≤ k*Q)
    (hk : 0 < k) (hQ : 0 < Q) (hN : Q*copiesPer n c ≤ N)
    (hw : N*((layerCount n c*n)*k) ≤ 2^w)
    (hs : n*n*(d+Q+1)*n^(c+3) ≤ 2^k) :
    ∃ bad : Finset (Draw n k w c), bad.card*n^c ≤ Fintype.card (Draw n k w c) ∧
      ∀ raw ∉ bad, ∀ (i : Fin m) (v : Fin n),
        let T := launch A id d Q raw
        BlackBox.localState B A (BlackBox.run B A T d (3*k) (T i v d)) i v d =
          BlackBox.alone B A i d v := by
  classical
  let b := 2*d+1
  let K := amps n (c+1)
  let uncovered := Finset.univ.filter (fun x : Coins n K => ¬ Agree G A b d (Padding.Execution.decode x))
  let cluster (x : Coins n K) := roots A b (Padding.Execution.decode x)
  let R (x : Coins n K) := blocked (h := copiesPer n c) (k := k) B A (cluster x) id d Q
  let E (x : Coins n K) := Finset.univ.filter (fun z : SeedBits (layerCount n c*n) k w => seedTape z ∈ R x)
  have cover (x : Coins n K) (hx : x ∉ uncovered) : Dense A (cluster x) (copiesPer n c) d := by
    apply dense_of_padded hA
    by_contra hh
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  refine ⟨failed uncovered E,conditional_tail hn _ _ (Padding.Execution.private_coin hA (by omega : 2*d<b) (c+1)) ?_,?_⟩
  · intro x hx
    let ports := n*n*(d+Q+1)
    have hp : 0 < ports := by dsimp [ports]; positivity
    have hh := blocked_count B (cluster x) id hid (cover x hx) hc hk hQ hN
    have hr : (R x).card*n^(c+3) ≤ Fintype.card (Tape (layerCount n c*n) k N) := by
      apply Nat.le_of_mul_le_mul_left _ hp
      calc
        ports*((R x).card*n^(c+3)) = (R x).card*(ports*n^(c+3)) := by ring
        _ ≤ (R x).card*2^k := Nat.mul_le_mul_left _ hs
        _ ≤ _ := hh
    have he := fair_transfer (R x) _ hr hw
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      4*((E x).card*n^(c+1)) ≤ n^2*((E x).card*n^(c+1)) := by
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_self_le_mul_self hn])
      _ = (E x).card*n^(c+3) := by ring
      _ ≤ _ := he
  · intro x hx i v
    have hj : ¬ (x.1 ∈ uncovered ∨ x.2 ∈ E x.1) :=
      fun e => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
    have ht := run_output B (cluster x.1) id (cover _ (fun h => hj (.inl h))) (seedTape x.2)
      (fun h => hj (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) i v
    simpa only [launch,clock_exact hA,cluster,b] using ht

end RestorableShortestPaths.Schedule.Private

