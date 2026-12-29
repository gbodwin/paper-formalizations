prelude
import ComparisonTree
namespace Sharp
open JointCover LocalGraph TraceBound
variable {n r b m : Nat} {l : List (E n)}

def matrix (b : Nat) (d : Int) (f : State n) : Mat n :=
  fun x y => if x = y then d else centered b f x y
abbrev Y (f : State n) := matrix 3 1 f

def val (b : Nat) (d : Int) (y : V n) (t : Nat) (x : V n) (l : List (E n)) :=
  Z (samples n b) fun f => prod b f l * TraceBound.power (matrix b d f) t x y

theorem recurrence (b : Nat) (d : Int) (x y : V n) (t : Nat) (l : List (E n)) :
    val b d y (t+1) x l = Z (vs n) (fun z =>
      (if x = z then d else 1)*val b d y t z (add x z l)) := by
  unfold val
  simp only [TraceBound.power,← left]
  rw [swap (samples n b) (vs n)
    (fun f z => prod b f l * (matrix b d f x z * TraceBound.power (matrix b d f) t z y))]
  apply congrZ; intro z _
  apply congrZ; intro f _
  have h : matrix b d f x z = (if x = z then d else centered b f x z) := rfl
  rw [h]
  by_cases hz : x = z
  · simp only [hz,add,↓reduceIte];ac_rfl
  · simp only [hz,add,↓reduceIte,prod,centered,Int.one_mul];ac_rfl

theorem grow {x z : V n} (h : clean l) : clean (add x z l) := by
  by_cases he : x = z
  · simpa [add,he]
  · rw [add,ite_eq_right he]
    intro e hh
    rcases List.mem_cons.mp hh with rfl|hh
    · rcases orient x z with g|g <;> rw [g] <;> first | exact he | exact Ne.symm he
    · exact h _ hh

theorem exact_total (x y : V n) (t : Nat) (hc : clean l) :
    val 3 1 y t x l = ↑(total 3 y t x l) := by
  induction t generalizing x l with
  | zero =>
    by_cases he : x = y
    · simp [val,total,TraceBound.power,he,avg];exact (Int.natAbs_of_nonneg (dense hc)).symm
    · simp [val,total,TraceBound.power,he,const]
  | succ t ih =>
    rw [recurrence,total,TraceBound.cast]
    apply congrZ;intro z _
    simp [ih z (grow hc)]

theorem upper (x y : V n) (t : Nat) (l : List (E n)) :
    (val b (-1) y t x l).natAbs ≤ total b y t x l := by
  induction t generalizing x l with
  | zero =>
    by_cases he : x = y <;> simp [val,total,TraceBound.power,he,const,avg]
  | succ t ih =>
    rw [recurrence,total]
    apply Nat.le_trans (triangle _ _)
    apply mono; intro z _
    rw [Int.natAbs_mul]
    by_cases he : x = z <;> simp [he] <;> apply ih

theorem trace_eq (n b t : Nat) (d : Int) :
    Z (samples n b) (fun f => tr (TraceBound.power (matrix b d f) t)) =
    Z (vs n) (fun x => val b d x t x []) := by
  unfold tr
  rw [swap (samples n b) (vs n) (fun f x => TraceBound.power (matrix b d f) t x x)]
  simp [val,prod]

def moment (n b t : Nat) (d : Int) :=
  (Z (samples n b) (fun f => tr (TraceBound.power (matrix b d f) t))).natAbs

theorem compare_trace (hp : 0 < b) (hb : n ≤ b*m) (hr : 4*m+1 ≤ r) (hm : 0 < m) :
    moment n b (2*m) (-1) * ((samples r 3).length*r) ≤
      moment r 3 (2*m) 1 * ((samples n b).length*n*b^(2*m)*2) := by
  have d : moment r 3 (2*m) 1 = mass (vs r) (fun y => total 3 y (2*m) y []) := by
    have hc : clean ([] : List (E r)) := by intro _ h;contradiction
    unfold moment;rw [trace_eq,← show
      (mass (vs r) (fun y => total 3 y (2*m) y []) : Int) =
        Z (vs r) (fun x => val 3 1 x (2*m) x []) from by
          rw [TraceBound.cast];exact congrZ fun x _ => (exact_total x x _ hc).symm]
    simp
  have per (x : V n) (y : V r) :
      (val b (-1) x (2*m) x []).natAbs * (samples r 3).length ≤
        total 3 y (2*m) y [] * ((samples n b).length*b^(2*m)*2) := by
    have p : Prefix [x] [] := ⟨by simp,by simp,[],by simp⟩
    have i : inj [x] (fun _ => y) := by simp [inj]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (upper x x _ _))
    apply Nat.le_of_mul_le_mul_right _ hp
    have h := compare hp hb hr hm (2*m) p i (.head _) (.head _) (by simp)
    simp only [List.length_singleton,Nat.pow_one,List.map_nil] at h
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  have h := mono (xs := vs n) (fun x _ => mono (xs := vs r) (fun y _ => per x y))
  simp only [mconst,mscale,WalkMix.left,size] at h
  rw [d,moment,trace_eq]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (triangle _ _))
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
end Sharp
