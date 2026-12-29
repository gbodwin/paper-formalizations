prelude
import Local48
namespace Gap48
open JointCover Corridor
variable {r x N L b : Nat}
theorem pricing (s : Scale r x N) :
    fee r N x = (90*r+1)*(80*r*H+H) := by
  unfold fee Coordinate.bill
  rw [Nat.one_mul,Nat.one_mul,s.size,←Nat.pow_add,s.dyadic,←Nat.pow_mul,
    Nat.log2_two_pow,Nat.mul_comm r]

theorem budget (s : Scale r x N) :
    0 < fee r N x ∧ 400*LocalGraph.bits N ≤ fee r N x ∧
    96*60*14*fee r N x*Duo47.cost N 16 ≤ x^5 := by
  rw [pricing s]
  have low : 400*LocalGraph.bits N ≤ 80*r*H+H := by
    unfold LocalGraph.bits H
    rw [s.logs.1]
    omega
  have le := Nat.le_trans low (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ (90*r)))
  refine ⟨Nat.lt_of_lt_of_le (by unfold LocalGraph.bits;omega) le,le,?_⟩
  have := s.logs.2
  have := s.pos
  have l : 90*r+1 ≤ 2^7*x := by omega
  have u : 80*r*H+H ≤ 2^51*x := by unfold H;omega
  calc
    _ ≤ 96*60*14*((2^7*x)*(2^51*x))*(2^24*x) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul l u)) s.cost
    _ = (96*60*14*2^7*2^51*2^24)*(x*x*x) := by ac_rfl
    _ ≤ x^2*(x*x*x) := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans
      (by decide) s.big) (Nat.le_self_pow (by decide) _))
    _ = x^5 := by rw [Nat.pow_succ x 4,Nat.pow_succ x 3,Nat.pow_succ x 2];ac_rfl

theorem nonempty (p : 0<b) : 0 < (edges b L).length := by
  let u := @node b L 0 ⟨0,p⟩
  let v := @node b L 1 ⟨0,p⟩
  have adj : Coordinate.Adj (edges b L) u v := by
    rw [rep];simp [graph,close,u,v,pos,node]
  rcases adj with h|h <;> exact List.length_pos_of_mem h

theorem ready (s : Scale r x N) (e : (vs (x^30) L).length=N) :
    Duo47.Setup (n:=len (x^30) L) id (vertex (x^30) L) (edges (x^30) L) js
      (region (x^30) L) 14 12 (x^10) H (fee r N x) N (LocalGraph.bits N) (LocalGraph.bits N) := by
  have p : 0<x^30 := Nat.pow_pos s.pos
  have hn : 0<N := by rw [s.size];exact Nat.pow_pos s.pos
  refine ⟨localGeometry p,fun i _ => unique p i,(host s e).2,simple,nonempty p,hn,
    (budget s).1,by decide,(budget s).2.1,Event38.simpleBudget hn ?_,
    Nat.le_trans (Nat.pow_le_pow_right hn (by decide : 5≤8)) (Nat.le_of_lt (LocalGraph.power N))⟩
  rw [←e]
  exact simple_size (phys:=id) full (fun _ _ h => h) _ simple
end Gap48
