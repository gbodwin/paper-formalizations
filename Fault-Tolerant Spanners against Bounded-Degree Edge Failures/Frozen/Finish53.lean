prelude
import Picker53
namespace Grow53
open JointCover Coordinate Event38 Duo47 Select49 Prose51 Repair52 Branch38
variable {u x N t D β W f : Nat} {input : Graph N}

def experiment (input : Graph N) (D u x W : Nat) :=
  driver input (concrete D u x) D u W (N*N+1) input []

theorem finish (hn : 0<N) (ht : 1≤t) (pf : 1≤f)
    (ch : mode D β) (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2) :
    (t=1 ∨ N≤f ∨ N<threshold N 1 D^40) ∧ risk [input] (Goal input f t D) (loss53 N) (N^5) ∨
    ¬(t=1 ∨ N≤f ∨ N<threshold N 1 D^40) ∧ ∃ u x W, Scale N t (threshold N 1 D) u x ∧
      W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧
      risk (experiment input D u x W) (Goal input f t D) (loss53 N) (N^5) ∧
      ∀ hist : List (History (N:=N) (concrete D u x)), hist.length ≤ N*N+1 →
        mass hist (fun h => spend h.1 (List.finRange (concrete D u x h.1).length)
          (concrete D u x h.1).get D u W h.2) ≤ (N*N+1)*budget53 N := by
  rcases uniform53 hn ht pf ch nd loop with a|⟨hard,u,x,W,z,l,r,_,ok⟩
  · exact .inl a
  have v := (certified z ch).1
  exact .inr ⟨hard,u,x,W,z,l,r,ok _ v,all_tapes v W⟩

theorem explicit_loss {ys : List (Graph N)} (hn : 0<N)
    (r : risk ys (Goal input f t D) (loss53 N) (N^5)) :
    risk ys (Goal input f t D) ((N*N+1)*2) (N^3) := by
  refine ⟨r.1,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn hn)
  rw [Nat.mul_assoc _ (N^3),←Nat.pow_two,←Nat.pow_add]
  apply Nat.le_trans r.2
  apply Nat.le_of_eq
  unfold loss53
  rw [Nat.pow_two]
  ac_rfl
end Grow53
