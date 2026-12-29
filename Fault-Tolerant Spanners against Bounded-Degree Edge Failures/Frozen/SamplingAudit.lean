prelude
import RandomRun
namespace Components
open Sample JointCover
variable {r g m q A L : Nat} {X Y Z : Type}

theorem inventory {cs : List (List Z)}
    (small : ∀ c ∈ cs, c.length ≤ m) (overlap : mass cs List.length ≤ g*m*q) :
    mass cs (fun c => c.length*c.length) ≤ g*m*m*q := by
  apply Nat.le_trans (mono (w := fun c : List Z => c.length*c.length)
    (fun c h => Nat.mul_le_mul_left c.length (small c h)))
  rw [mscale]
  exact Nat.le_trans (Nat.mul_le_mul_right _ overlap) (Nat.le_of_eq (by ac_rfl))

theorem many_covers [DecidableEq Y] {pool : List Y} {xs : List X}
    {take : X → List Y} {out : X → List (E ((r^5)^3) ((r^5)^5))}
    (hr : 2 ≤ r)
    (hp : pool.length ≤ (r^5)^3*(r^5)^5*(r^5)^5*(10*r^4))
    (ok : ∀ x ∈ xs, (take x).Nodup ∧ take x ⊆ pool)
    (marg : ∀ e ∈ pool, count xs (fun x => e ∈ take x)*(r^5)^8 ≤ xs.length*(A*(r^5)^2)) :
    count xs (fun x => success ((r^5)^3) ((r^5)^5) L (take x).length (out x))*r ≤
      xs.length*(20*L*A) := by
  have h5 : 2 ≤ r^5 := Nat.le_trans (by decide : 2 ≤ 2^5) (Nat.pow_le_pow_left hr _)
  have hm : 1 < (r^5)^5 := Nat.le_trans h5 (by
    simpa using Nat.pow_le_pow_right (n := r^5) (by omega) (by decide : 1 ≤ 5))
  have h := upper (out := out) (L := L) (Nat.pow_pos (by omega)) hm
    (W := (r^5)^2) (A := A) hp ok (by rw [← Nat.pow_add]; exact marg)
  apply Nat.le_of_mul_le_mul_right (c := r^4*(r^5)^2)
    _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  rw [Nat.mul_assoc _ r,Nat.mul_assoc r (r^4) _ |>.symm,Nat.mul_comm r (r^4),← Nat.pow_succ,
    Nat.mul_comm (r^5) ((r^5)^2),← Nat.pow_succ]
  exact Nat.le_trans h (Nat.le_of_eq (by rw [show 20 = 2*10 by decide]; ac_rfl))

theorem joint_to_overall {xs : List X} {valid event : X → Prop} {N a : Nat}
    (h : count xs (fun x => valid x ∧ event x)*N ≤ xs.length*a) :
    count xs event*N ≤ xs.length*a + count xs (fun x => ¬ valid x)*N := by
  apply Nat.le_trans _ (Nat.add_le_add_right h _)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold count
  rw [← mplus]
  apply mono
  intro x _
  by_cases he : event x <;> by_cases hv : valid x <;> simp [he,hv]
end Components

namespace Lottery
open JointCover Sample
theorem prefix_error {X Y : Type} {xs : List X} {law : X → List Y}
    {good : Y → Prop} {valid : X → Prop} {N : Nat}
    (ok : ∀ x ∈ xs, valid x → safe (law x) good N) :
    count (xs.flatMap law) (fun y => ¬ good y)*N ≤
      (xs.flatMap law).length + mass xs (fun x => bit (¬valid x)*(law x).length)*N := by
  rw [count,mjoin,← mscale,List.length_flatMap,← mscale]
  change _ ≤ mass xs (fun x => (law x).length) + _
  rw [← mplus]
  apply mono
  intro x hx
  by_cases hv : valid x
  · exact Nat.le_trans (ok x hx hv).2 (Nat.le_add_right _ _)
  · rw [yes hv,Nat.one_mul]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_right
    rw [← Nat.mul_one (law x).length,← mconst]
    apply mono
    intro y _
    by_cases hy : good y <;> simp [hy]
end Lottery
