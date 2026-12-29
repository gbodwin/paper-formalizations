prelude
import Toll
namespace TraceBound
open JointCover LocalGraph
variable {n b m X D : Nat}
abbrev Mat (n : Nat) := V n → V n → Int
abbrev Vec (n : Nat) := V n → Int
def centered (b : Nat) (f : State n) : Mat n := fun x y => entry b f (key x y)
def power (A : Mat n) : Nat → Mat n
  | 0 => fun x y => if x = y then 1 else 0
  | t+1 => fun x y => Z (vs n) fun z => A x z * power A t z y
def tr (A : Mat n) := Z (vs n) fun x => A x x

theorem expand (f : State n) (t : Nat) (x y : V n) :
    power (centered b f) t x y =
      Z (words n t) (fun w => if last x w = y then prod b f (chain x w) else 0) := by
  induction t generalizing x with
  | zero => simp [power,words,last,prod,chain]
  | succ t ih =>
    rw [power,words]
    have joinZ {A B : Type} (l : List A) (g : A → List B) (w : B → Int) :
        Z (l.flatMap g) w = Z l (fun a => Z (g a) w) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons,cons,← ih]
        simp only [Z,List.map_append,List.sum_append]
    rw [joinZ]
    apply congrZ
    intro z _
    rw [ih,← left]
    simp only [Z,List.map_map,Function.comp_def,last,chain,prod,centered]
    apply congrArg List.sum
    apply List.map_congr_left
    intro w _
    split <;> simp

theorem diagonal_bound (hb : 0 < b) (hd : X ≤ D) (hn : n ≤ b*D) (hx : 1+2*m ≤ X)
    (x : V n) :
    (Z (samples n b) (fun f => power (centered b f) (2*m) x x)).natAbs ≤
      (samples n b).length * (8*(b*b)*X*D)^m := by
  simp only [expand]
  rw [swap (samples n b) (words n (2*m))
    (fun f w => if last x w = x then prod b f (chain x w) else 0)]
  apply Nat.le_trans (triangle _ _)
  have hw (w) (h : w ∈ words n (2*m)) :
      (Z (samples n b) (fun f => if last x w = x then prod b f (chain x w) else 0)).natAbs ≤
      (samples n b).length*2^m*toll b [x] w m := by
    by_cases he : last x w = x
    · simpa only [avg,he,↓reduceIte] using single hb x h
    · simp [he,const]
  apply Nat.le_trans (mono hw)
  rw [WalkMix.left]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < X) : 0 < X^m)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (count hd hn [x] (by simpa) m))
  apply Nat.le_of_eq
  rw [Nat.pow_mul, Nat.mul_assoc (samples n b).length,← Nat.mul_pow,← Nat.mul_pow,
    Nat.mul_assoc (samples n b).length,← Nat.mul_pow]
  apply congrArg
  apply congrArg (·^m)
  rw [Nat.pow_two,show 8=2*2*2 by decide]
  ac_rfl

theorem trace_moment (hb : 0 < b) (hd : X ≤ D) (hn : n ≤ b*D) (hx : 1+2*m ≤ X) :
    (Z (samples n b) (fun f => tr (power (centered b f) (2*m)))).natAbs ≤
      (samples n b).length * n * (8*(b*b)*X*D)^m := by
  unfold tr
  rw [swap (samples n b) (vs n) (fun f x => power (centered b f) (2*m) x x)]
  apply Nat.le_trans (triangle _ _)
  apply Nat.le_trans (mono fun x _ => diagonal_bound hb hd hn hx x)
  rw [mconst,size]; exact Nat.le_of_eq (by ac_rfl)
end TraceBound
