prelude
import NetForms
namespace Sharp
open LocalGraph JointCover TraceBound
def offset : Nat := 2960
def K : Nat := offset+40
variable {n m : Nat}

theorem peaks (k : Nat) (hk : 3000 ≤ k) (hn : n = 5*m) (hm : 0 < m) :
    mass (samples n 3) (fun f => peak (Y f)^m) ≤
      (samples n 3).length * (2^k*m*(n*n))^m := by
  let L := (samples n 3).length * (2^40*m*(n*n))^m
  let h := fun (x y : Vec n) (f : State n) => sq (form (Y f) x y)^m
  have step (x : Vec n) (hx : x ∈ net n) :
      mass (samples n 3) (fun f => mass (net n) (fun y => h x y f)) ≤ (net n).length * L := by
    rw [← swapMass (net n) (samples n 3) (h x),← mconst]
    exact mono fun _ hy => forms hx hy hm
  apply Nat.le_trans (mono fun f _ => peak_sum (Y f) m)
  rw [mplus,mconst,Nat.mul_one,swapMass (samples n 3) (net n)
    (fun f x => mass (net n) (fun y => h x y f))]
  apply Nat.le_trans (Nat.add_le_add_left (mono step) _)
  rw [mconst]
  have hp : (samples n 3).length ≤ L :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm)
      (Nat.mul_pos (by omega) (by omega))))
  have hq : (net n).length ≤ 2^(1290*m) := by
    apply Nat.le_trans (net_size n)
    rw [show 1290*m=2*(129*n) by omega,Nat.pow_mul 2 2]
    exact Nat.pow_le_pow_left (by decide) _
  have h₁ := Nat.mul_le_mul hq (Nat.mul_le_mul_right L hq)
  have h₂ := Nat.le_trans hp (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=2580*m)))
  rw [← Nat.mul_assoc (2^_),← Nat.pow_add,show 1290*m+1290*m=2580*m by omega] at h₁
  apply Nat.le_trans (Nat.add_le_add h₂ h₁)
  rw [← Nat.two_mul,← Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
  apply Nat.le_trans (Nat.mul_le_mul_right L (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by unfold offset;omega : 2580*m+1 ≤ offset*m)))
  unfold L
  rw [Nat.pow_mul,Nat.mul_left_comm _ (samples n 3).length,← Nat.mul_pow]
  have aux (x : Nat) : 2^x*(2^40*m*(n*n))=2^(x+40)*m*(n*n) := by
    rw [Nat.pow_add];ac_rfl
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.le_trans (Nat.le_of_eq (aux offset))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk))

theorem symY (f : State n) : Symm (Y f) := by
  intro i j
  by_cases he : i = j
  · rw [he]
  · rw [Y,matrix,matrix,ite_eq_right he,ite_eq_right (Ne.symm he)]
    exact center_sym _ _ _ _

theorem dense_trace (k : Nat) (hk : 3000 ≤ k) (hn : n = 5*m) (hm : 0 < m) :
    moment n 3 (2*m) 1 ≤ (samples n 3).length * n * (2^k*m)^m := by
  have hp : 0 < n := by omega
  have bound (f : State n) :
      (tr (power (Y f) (2*m))).natAbs * (n*n)^m ≤ n*peak (Y f)^m :=
    trace (uniform hp (symY f) (Nat.le_max_left 1 _) (peak_test (Y f))) (symY f)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) (Nat.mul_pos hp hp))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (triangle _ _))
  rw [← mscale]
  apply Nat.le_trans (mono fun f _ => bound f)
  rw [WalkMix.left]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (peaks k hk hn hm))
  rw [Nat.mul_pow (2^k*m)]
  rw [Nat.mul_left_comm n, Nat.mul_assoc (samples n 3).length n, Nat.mul_assoc (samples n 3).length, Nat.mul_assoc]; exact Nat.le_refl _
end Sharp
