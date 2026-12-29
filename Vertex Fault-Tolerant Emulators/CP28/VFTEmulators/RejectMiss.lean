import VFTEmulators.RejectCut
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

theorem bern {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    n^i * n ≤ (n-1)^i*n + n^i*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step := Nat.mul_le_mul_right (n-1) ih
    have h : n-1+1=n := by omega
    calc
      _ = n^i*n*(n-1)+n^i*n := by rw [pow_succ,← mul_add_one,h]
      _ ≤ ((n-1)^i*n+n^i*i)*(n-1)+n^i*n := Nat.add_le_add_right step _
      _ = (n-1)^(i+1)*n + (n^i*i*(n-1)+n^i*n) := by ring
      _ ≤ (n-1)^(i+1)*n + (n^i*i*n+n^i*n) := by gcongr;omega
      _ = _ := by ring

theorem piece {n i : ℕ} (hn : 2 ≤ n) (hi : 2*i ≤ n) :
    n^i ≤ 2*(n-1)^i := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
  nlinarith only [bern hn i,Nat.mul_le_mul_left (n^i) hi]

theorem constant {n : ℕ} (hn : 2 ≤ n) :
    n^(2*n) ≤ 64*(n-1)^(2*n) := by
  have b : n^n ≤ 8*(n-1)^n := by
    let m := n/2
    have sm : 2*m ≤ n := by unfold m;omega
    have sl : 2*(n-(m+m)) ≤ n := by unfold m;omega
    have z : m+m+(n-(m+m)) = n := by omega
    calc
      _ = n^m*n^m*n^(n-(m+m)) := by rw [← pow_add,← pow_add,z]
      _ ≤ 2*(n-1)^m*(2*(n-1)^m)*(2*(n-1)^(n-(m+m))) :=
        Nat.mul_le_mul (Nat.mul_le_mul (piece hn sm) (piece hn sm)) (piece hn sl)
      _ = 8*((n-1)^m*(n-1)^m*(n-1)^(n-(m+m))) := by ring
      _ = _ := by rw [← pow_add,← pow_add,z]
  rw [two_mul,pow_add,pow_add]
  exact (Nat.mul_le_mul b b).trans_eq (by ring)

end
end VFTEmulators.Reject
