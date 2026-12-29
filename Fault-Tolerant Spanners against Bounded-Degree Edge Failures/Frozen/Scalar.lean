prelude
import MatchedMoment
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n : Nat} {e : E n}

theorem variation (x y : Int) (k : Nat) :
    (x^(k+1)-y^(k+1)).natAbs ≤ (k+1)*(x-y).natAbs*(x.natAbs^k+y.natAbs^k) := by
  let a := max x.natAbs y.natAbs
  have hy : y.natAbs ≤ a := Nat.le_max_right _ _
  have hx : x.natAbs ≤ a := Nat.le_max_left _ _
  have h (t : Nat) : (x^(t+1)-y^(t+1)).natAbs ≤ (t+1)*(x-y).natAbs*a^t := by
    induction t with
    | zero => simp [Int.pow_succ]
    | succ t ih =>
      have eq : x^(t+1+1)-y^(t+1+1) = x^(t+1)*(x-y)+(x^(t+1)-y^(t+1))*y := by
        rw [Int.pow_succ x (t+1),Int.pow_succ y (t+1)];grind
      rw [eq]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _))
        (Nat.mul_le_mul ih hy))
      rw [Nat.pow_succ,Nat.succ_mul (t+1),Nat.add_mul ((t+1)*_)]
      exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (h k)
  apply Nat.mul_le_mul_left
  unfold a
  cases Nat.le_total x.natAbs y.natAbs with
  | inl h => rw [Nat.max_eq_right h];omega
  | inr h => rw [Nat.max_eq_left h];omega

def coin (f : State n) (e : E n) : Int := if f e then 2 else -1
def sum (w : E n → Int) (f : State n) := Z (allPairs n) fun a => coin f a * w a
def erase (e : E n) (f : State n) : State n := fun z => if z = e then false else f z

theorem away {X : Type} (g : State n → X) (e : E n) :
    Coins.Away e (fun f => g (erase e f)) := by
  intro f f' h
  apply congrArg g
  funext z; by_cases he : z = e <;> simp [erase,he,h]

theorem cancel (g : State n → Int) (e : E n) :
    Z (samples n 3) (fun f => coin f e * g (erase e f)) = 0 := by
  have hh := signed_heads (by decide : 0 < 3) (away g e)
  let F := fun f => g (erase e f)
  have h (f) : coin f e * F f = 3*(if f e then F f else 0)-F f := by
    unfold coin;cases f e <;>simp <;>omega
  rw [congrZ (fun f _ => h f),sub,left]
  change Z _ (fun f => if f e then F f else 0) * (3 : Nat) = Z (samples n 3) F at hh
  omega

theorem erase_cost (g : State n → Nat) (e : E n) :
    mass (samples n 3) (fun f => g (erase e f)) ≤ 2 * mass (samples n 3) g := by
  let F := fun f => g (erase e f)
  have hh : mass (samples n 3) (fun f => if f e then F f else 0)*3 = mass (samples n 3) F :=
    Coins.heads (by decide) (pair e) (away g e)
  have hl : mass (samples n 3) F ≤ mass (samples n 3) g +
      mass (samples n 3) (fun f => if f e then F f else 0) := by
    rw [← mplus]
    apply mono;intro f _
    cases he : f e with
    | true => simp
    | false =>
      have he' : erase e f = f := by
        funext x;by_cases h : x = e <;> simp [erase,h,he]
      simp [F,he']
  change mass (samples n 3) F ≤ _
  omega

theorem change_one (w : E n → Int) (f : State n) (e : E n) :
    (sum w f - sum w (erase e f)).natAbs ≤ 3*(w e).natAbs := by
  have nd' : (allPairs n).Nodup := by
    refine Grid.uniqJoin (nd _) Prod.fst (fun x => Grid.uniqMap (nd _) ?_) ?_
    · exact fun _ _ h => (Prod.mk.inj h).2
    · intro x a h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
  rw [sum,sum,← sub]
  apply Nat.le_trans (triangle _ _)
  have hz (z : E n) (hne : z ≠ e) :
      (coin f z*w z - coin (erase e f) z*w z).natAbs = 0 := by simp [coin,erase,hne]
  apply one_owner nd' (j := e)
  · intro z _
    by_cases he : z = e
    · subst z;rw [← Int.sub_mul,Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (by unfold coin;split <;> split <;> decide)
    · simp [hz z he]
  · exact fun z _ h => hz z (Ne.symm h)
end Sharp
