prelude
import Explore
namespace TraceBound
open LocalGraph JointCover
variable {n b t X D k : Nat}
theorem fresh_le (seen w : List (V n)) : fresh seen w ≤ w.length := by
  induction w generalizing seen with
  | nil => simp [fresh]
  | cons x w ih =>
    rw [fresh,List.length_cons]; have := ih (x::seen);split <;> omega

theorem old {seen : List (V n)} {z : V n} (hz : z ∈ seen) (w : List (V n)) :
    toll b seen (z::w) k = toll b (z::seen) w k * b := by
  simp only [toll,fresh,ite_eq_left hz,Nat.add_zero,List.length_cons]
  have := fresh_le (z::seen) w
  rw [show w.length+1-fresh (z::seen) w = (w.length-fresh (z::seen) w)+1 by omega,Nat.pow_succ]
  split <;> simp
theorem new {seen : List (V n)} {z : V n} (hz : z ∉ seen) (w : List (V n)) :
    toll b seen (z::w) (k+1) = toll b (z::seen) w k := by simp [toll,fresh,hz]

theorem count (hd : X ≤ D) (hn : n ≤ b*D) (seen : List (V n))
    (hs : seen.length + t ≤ X) (k : Nat) :
    mass (words n t) (fun w => toll b seen w k)*X^k ≤ (2*b*X)^t * D^k := by
  induction t generalizing seen k with
  | zero =>
    simpa [words,toll,fresh] using Nat.pow_le_pow_left hd k
  | succ t ih =>
    let a := (2*b*X)^t
    let c := a*D^k*b
    let u := fun z : V n => mass (words n t) (fun w => toll b seen (z::w) k)*X^k
    have h (z : V n) (i : Nat) := ih (z::seen) (by rw [List.length_cons]; omega) i
    have p (z : V n) : u z * D ≤ (if decide (z ∈ seen) then c*D else 0) + a*D^k*X := by
      by_cases hz : z ∈ seen
      · simp only [u,old hz,mscale,decide_eq_true hz,↓reduceIte]
        apply Nat.le_trans _ (Nat.le_add_right _ _)
        rw [Nat.mul_right_comm _ b]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h z k))
      · simp only [hz,decide_false,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        unfold u
        cases k with
        | zero => simp [toll,fresh,hz,mconst]
        | succ k =>
          simp only [new hz,Nat.pow_succ]
          rw [← Nat.mul_assoc]
          apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h z k)))
          exact Nat.le_of_eq (by unfold a;ac_rfl)
    have hp : 0 < D := by omega
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [words,mjoin]
    simp only [Fabric.mapMass]
    rw [← mscale,← mscale]
    apply Nat.le_trans (mono (xs := vs n) (fun z _ => p z))
    rw [mplus,← Moving.portion,mconst,mconst,LocalGraph.size]
    have ht : ((vs n).filter fun z => decide (z ∈ seen)).length ≤ X :=
      Nat.le_trans (List.Nodup.length_le_of_subset ((nd n).filter _ : ((vs n).filter fun z => decide (z ∈ seen)).Nodup)
        (show _ ⊆ seen from fun _ he => of_decide_eq_true (List.mem_filter.mp he).2)) (by omega)
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ hn))
    rw [Nat.pow_succ (2*b*X)]
    have eq : (b*D)*(a*D^k*X) = X*(c*D) := by unfold c;ac_rfl
    rw [eq,← Nat.two_mul]
    exact Nat.le_of_eq (by unfold c a;ac_rfl)
end TraceBound
