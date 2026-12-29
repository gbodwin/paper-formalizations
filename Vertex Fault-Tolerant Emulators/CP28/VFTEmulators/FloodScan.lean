import VFTEmulators.FloodHistory
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)

variable (tape : PathCoins (Node c) c.d)
def actualPred (e : Sym2 V) :=
  forces (input c) (pastState tape e).2 (undirected W) ff 5 (orientation e).1 (orientation e).2
def policy (e : Sym2 V) :=
  chooseFaults (actualPred tape e) (pref (pastState tape e).2 e)
theorem prefAgree {G B : Graph V} (h : agree G B) : pref G = pref B := by
  have eq : nb G = nb B := by
    funext b
    ext e
    rw [neighbors,neighbors,Adj,Adj]
    exact and_congr_right (h _ _)
  funext e
  induction e using Sym2.ind with
  | _ i j =>
    change prefAux G i j = prefAux B i j
    cases i <;> cases j <;> simp [prefAux,markW,eq]
theorem sameHistory (o : Room c) (e : Sym2 V) :
    agree (pastState tape e).2 (H (draws rank tape) e) := by
  have h := reconstruct tape o _ _ (firstPart e).1 (firstPart e).2.1
  unfold pastState
  rw [H,← history tape o e]
  exact h
theorem faultEq (o : Room c) : policy tape = chosen (draws rank tape) := by
  funext e
  have h := sameHistory tape o e
  have eq : actualPred tape e = predicate (draws rank tape) e :=
    funext fun T => propext (sameTest h e T)
  rw [policy,chosen,eq,prefAgree h]

def actualSpan := (run tape (queue c)).1.toFinset
def plain (G : Graph V) (B : Sym2 V → Finset V) : VFTEmulators.Inter.View V G 3 where
  G := G
  π := id
  rank := rank
  F := B
  inj := unique.injOn
  inc := by intro e a1;rw [flat];exact a1
  unique := by intro e _ g _ eq;simpa only [flat] using eq
def scanView := plain (actualSpan tape) (policy tape)
theorem valid (o : Room c) (e : Sym2 V) (h : e ∈ actualSpan tape) :
    actualPred tape e (policy tape e) := by
  rw [faultEq tape o]
  apply (sameTest (sameHistory tape o e) e _).mpr
  unfold actualSpan at h
  rw [finalSpan tape o] at h
  induction e using Sym2.ind with
  | _ i j => exact sound h

theorem scanBlocks (o : Room c) (ok : Calm (draws rank tape)) :
    Reject.blocks (scanView tape) (X c) (Y c) (Ws c) Ai u v D (c.p*c.h) := by
  unfold scanView actualSpan
  rw [finalSpan tape o,faultEq tape o]
  exact goodBlocks o ok

end
end VFTEmulators.Overflow
