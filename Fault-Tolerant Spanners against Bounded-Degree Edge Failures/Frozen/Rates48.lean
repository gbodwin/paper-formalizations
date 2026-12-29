prelude
import Failure48
namespace Gap48
open JointCover Corridor Event38 PairLaw Sample
variable {b L n c W a T P Q x : Nat}

def Viable (v : Fin n → V b L) (c W a : Nat) (f : LocalGraph.State n) :=
  (∀ i, W ≤ load id (LocalGraph.graph f) i*a) ∧ Possible v c f

theorem everyRate {v : Fin n → V b L} (surj : ∀ z, ∃ i, v i = z)
    (hx : 0 < x) (ha : 0 < a) (hn : 0 < n) (small : x ≤ n^5)
    (scale : n ≤ (x^9)^T) (hd : 36*Sharp.floorDeg Sharp.K n ≤ x^9)
    (bad : b*b*(c*Duo47.cost n T)<L) (hp : P ≤ Q) (hq : 0<Q) :
    count (ER n P Q) (Viable v c (x^10) a)*x ≤ (ER n P Q).length*a := by
  by_cases h : n*P < x^9*Q
  · let i : Fin n := ⟨0,hn⟩
    have e : count (ER n P Q) (Viable v c (x^10) a)*(x^10) ≤
        mass (ER n P Q) (fun f => load id (LocalGraph.graph f) i*a) :=
      weighted (fun _ _ ok => ok.1 i)
    rw [mscale] at e
    have t := Nat.mul_le_mul_right Q e
    rw [Nat.mul_right_comm _ a,mean hp] at t
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos hx (n:=9)) hq)
    calc
      _ = count (ER n P Q) (Viable v c (x^10) a)*(x^10)*Q := by rw [Nat.pow_succ x 9];ac_rfl
      _ ≤ _ := t
      _ = ((n-1)*P)*((ER n P Q).length*a) := by ac_rfl
      _ ≤ (x^9*Q)*((ER n P Q).length*a) :=
        Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1)) (Nat.le_of_lt h))
      _ = _ := Nat.mul_comm _ _
  · have h' := Nat.le_of_not_gt h
    have np := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hx) hq) h'
    have pos : 0<P := Nat.pos_of_mul_pos_left np
    have d : 36*Q*Sharp.floorDeg Sharp.K n ≤ n*P := by
      rw [Nat.mul_right_comm];exact Nat.le_trans (Nat.mul_le_mul_right _ hd) h'
    have t : n*Q^T ≤ (n*P)^T := Nat.le_trans (Nat.mul_le_mul_right _ scale)
      (by rw [←Nat.mul_pow];exact Nat.pow_le_pow_left h' _)
    have k := (lemma_B_1 pos hp (Nat.le_refl n) d t).2
    have sub : count (ER n P Q) (Viable v c (x^10) a) ≤
        count (ER n P Q) (fun f => ¬Success P Q T f) := by
      apply mono
      intro f _
      have e : Viable v c (x^10) a f → ¬Success P Q T f := by
        intro yes ok
        apply barrier surj ok.2 _ bad yes.2
        intro i
        have m := Nat.lt_of_lt_of_le np (ok.1 i).1
        exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right m)
      unfold bit
      by_cases y : Viable v c (x^10) a f
      · simp [y,e y]
      · simp only [y, ↓reduceIte, Nat.zero_le]
    exact Nat.le_trans (Nat.mul_le_mul sub small) (Nat.le_trans k (Nat.le_mul_of_pos_right _ ha))
end Gap48
