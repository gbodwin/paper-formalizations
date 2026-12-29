prelude
import Sequence38
namespace Event38
open LocalGraph JointCover PairLaw Rounding Sample
variable {n N W a T P Q : Nat}

theorem coins (xs : List (E n)) :
    draw false (toss P Q) xs = Tickets.law false (fun _ => toss P Q) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [draw,Tickets.law,ih]; rfl

theorem marginal (h : P ≤ Q) (e : E n) :
    mass (ER n P Q) (fun f => if f e then 1 else 0)*Q = P*(ER n P Q).length := by
  have he := Tickets.marginal false (fun _ : E n => toss P Q) (pair e)
    (fun b => if b then 1 else 0)
  have sz : (toss P Q).length = Q := by simp [toss];omega
  have hz : mass (toss P Q) (fun b => if b then 1 else 0) = P := by
    simp [mass,toss,List.map_replicate]
  rw [sz,hz] at he
  rw [ER,coins];exact he

theorem mean (h : P ≤ Q) (x : V n) :
    mass (ER n P Q) (fun f => load id (graph f) x)*Q =
      (n-1)*(P*(ER n P Q).length) := by
  have deg (f : State n) : load id (graph f) x =
      mass (row x) (fun y => if f (key x y) then 1 else 0) := by
    rw [valence,adj,← Nat.mul_one (List.length _),← mconst,Moving.portion]
    rfl
  simp only [deg]
  rw [swapMass (ER n P Q) (row x) (fun f y => if f (key x y) then 1 else 0),← mscale]
  simp only [marginal h,mconst,row_len]

theorem scarcity (hn : 0 < n) (ha : 0 < a) (hp : P ≤ Q) :
    count (ER n P Q) (Ready W a T) * (W*Q) ≤
      (ER n P Q).length * (a*(n-1)*P) := by
  let x : V n := ⟨0,hn⟩
  have hs : count (ER n P Q) (Ready W a T)*floorLoad W a ≤
      mass (ER n P Q) (fun f => load id (graph f) x) :=
    weighted (fun _ _ h => h.low x)
  calc
    _ ≤ count (ER n P Q) (Ready W a T) * ((a*floorLoad W a)*Q) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      exact floor_ok (by omega)
    _ = count (ER n P Q) (Ready W a T)*floorLoad W a*Q*a := by ac_rfl
    _ ≤ mass (ER n P Q) (fun f => load id (graph f) x)*Q*a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ = _ := by rw [mean hp];ac_rfl

theorem hostRate (hn : 0 < n) (ha : 0 < a) (hw : 0 < W) (hu : W ≤ 6*N) :
    count (ER n W (6*N)) (Ready W a T) * (6*N) ≤
      (ER n W (6*N)).length * (a*(n-1)) := by
  apply Nat.le_of_mul_le_mul_right _ hw
  rw [Nat.mul_assoc,Nat.mul_comm (6*N),Nat.mul_assoc (List.length _)]
  exact scarcity hn ha hu
end Event38
