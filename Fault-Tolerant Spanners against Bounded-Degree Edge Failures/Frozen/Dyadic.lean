prelude
import Moment
namespace TraceBound
open LocalGraph
variable {n : Nat} {A : Mat n}

def dot (u v : Vec n) := Z (vs n) fun x => u x * v x
def mv (A : Mat n) (v : Vec n) : Vec n := fun x => dot (A x) v
def Symm (A : Mat n) := ∀ x y, A x y = A y x
theorem center_sym (b : Nat) (f : State n) : Symm (centered b f) := by
  intro x y; rw [centered,centered,commute]
theorem dot_pos (v : Vec n) : 0 ≤ dot v v := nn fun _ _ => square _

theorem cs (u v : Vec n) : dot u v * dot u v ≤ dot u u * dot v v := by
  have h (i j : V n) :
      u i*v i*(u j*v j)+u i*v i*(u j*v j) ≤ u i*u i*(v j*v j)+v i*v i*(u j*u j) := by
    have e := square (u i*v j - v i*u j)
    have he : (u i*v j - v i*u j)*(u i*v j - v i*u j) =
        u i*u i*(v j*v j)+v i*v i*(u j*u j) -
        (u i*v i*(u j*v j)+u i*v i*(u j*v j)) := by grind
    omega
  have g := monoZ (l := vs n) (fun i _ => monoZ (l := vs n) (fun j _ => h i j))
  simp only [plus,left,right] at g
  unfold dot
  rw [Int.mul_comm (Z (vs n) (fun i => v i*v i))] at g
  omega

theorem diagonal (v : Vec n) (x : V n) :
    Z (vs n) (fun y => if x = y then v y else 0) = v x := by
  let a := fun y => (v y).toNat
  let c := fun y => (-v y).toNat
  have h (w : V n → Nat) := congrArg Int.ofNat (WalkMix.diagonal x w)
  have ha := h a
  have hc := h c
  change (↑(JointCover.mass (vs n) (fun y => if x = y then a y else 0)) : Int) = ↑(a x) at ha
  change (↑(JointCover.mass (vs n) (fun y => if x = y then c y else 0)) : Int) = ↑(c x) at hc
  rw [cast] at ha hc
  have he (y : V n) : (if x = y then v y else 0) =
      (↑(if x = y then a y else 0) : Int) - ↑(if x = y then c y else 0) := by
    unfold a c; split <;> simp <;> omega
  rw [congrZ (fun y _ => he y),sub,ha,hc]; unfold a c; omega

theorem compose (A : Mat n) (r s : Nat) (x y : V n) :
    power A (r+s) x y = Z (vs n) fun z => power A r x z * power A s z y := by
  induction r generalizing x with
  | zero =>
    rw [Nat.zero_add,power,← diagonal (fun z => power A s z y) x]
    apply congrZ; intro z _;by_cases h : x = z <;> simp [h]
  | succ r ih =>
    rw [Nat.succ_add,power]
    simp only [ih,power,← right,← left,Int.mul_assoc]
    exact swap _ _ (fun z w => A x z * (power A r z w * power A s w y))

theorem even (r : Nat) (h : Symm (power A r)) (x y : V n) :
    power A (2*r) x y = dot (power A r x) (power A r y) := by
  rw [Nat.two_mul,compose]; apply congrZ; intro z _; rw [h z y]
theorem one (A : Mat n) : power A 1 = A := by
  funext x y
  rw [power,← diagonal (A x) y]
  apply congrZ
  intro z _
  by_cases h : y = z <;> simp [power,h,Ne.symm]

theorem symmetric (s : Symm A) (r : Nat) : Symm (power A r) := by
  induction r with
  | zero => intro x y; by_cases h : x = y <;> simp [power,h,Ne.symm]
  | succ r ih =>
    intro x y
    rw [compose A r 1,one,power]
    apply congrZ
    intro z _
    rw [ih x z,s z y,Int.mul_comm]

theorem positive (s : Symm A) (r : Nat) : 0 ≤ tr (power A (2*r)) := by
  apply nn; intro x _
  rw [even r (symmetric s r)]
  exact dot_pos _

def Bound (A : Mat n) (H : Int) := ∀ u, dot (mv A u) (mv A u) ≤ H*dot u u
theorem frobenius (s : Symm A) (r : Nat) : Bound (power A r) (tr (power A (2*r))) := by
  intro u
  unfold tr
  rw [← right]
  apply monoZ
  intro x _
  rw [even r (symmetric s r)]
  exact cs _ _

theorem pairing (s : Symm A) (r : Nat) (u : Vec n) :
    dot (mv (power A r) u) (mv (power A r) u) = dot (mv (power A (2*r)) u) u := by
  have h (x : V n) : power A (2*r) x = fun y =>
      Z (vs n) (fun z => power A r x z * power A r z y) := by
    funext y; rw [Nat.two_mul,compose]
  have h' (x : V n) : mv (power A (2*r)) u x =
      Z (vs n) (fun z => power A r z x * mv (power A r) u z) := by
    rw [mv,h,dot]
    simp only [← right,Int.mul_assoc]
    rw [swap (vs n) (vs n) (fun y z => power A r x z * (power A r z y*u y))]
    apply congrZ; intro z _
    rw [left,symmetric s r x z];rfl
  have eq (x : V n) : mv (power A r) u x * mv (power A r) u x =
      Z (vs n) (fun y => (power A r x y * mv (power A r) u x)*u y) := by
    rw [Int.mul_comm]
    conv => lhs; rhs; unfold mv dot
    rw [← left]; apply congrZ; intro _ _;ac_rfl
  unfold dot
  simp only [eq,h',← right]
  exact swap _ _ (fun x y => (power A r x y * mv (power A r) u x)*u y)
end TraceBound
