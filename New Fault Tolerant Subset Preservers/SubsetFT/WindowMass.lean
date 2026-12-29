import SubsetFT.RouteWindows
namespace SubsetFT.Draw.Lottery
open Std
variable {α : Type} {n m : Nat} {U : List α}

/-- The exact paper sample at rate m/n, with integer outcome masses. -/
def sum (n m : Nat) : List α → (List α → Nat) → Nat
| [], f => f []
| z::U, f => m*sum n m U (fun W => f (z::W)) + (n-m)*sum n m U f

theorem add (n m : Nat) (U : List α) (f g : List α → Nat) :
    sum n m U (fun W => f W+g W) = sum n m U f+sum n m U g := by
  induction U generalizing f g with
  | nil => rfl
  | cons z U ih =>
    simp only [sum,ih (fun W => f (z::W)) (fun W => g (z::W)),ih f g,Nat.mul_add]
    omega

theorem mult (n m : Nat) (U : List α) (k : Nat) (f : List α → Nat) :
    sum n m U (fun W => k*f W) = k*sum n m U f := by
  induction U generalizing f with
  | nil => rfl
  | cons z U ih =>
    rw [sum,sum,ih f,ih (fun W => f (z::W)),Nat.mul_add k,Nat.mul_left_comm m k,
        Nat.mul_left_comm (n-m) k]

theorem const (le : m ≤ n) (U : List α) (v : Nat) :
    sum n m U (fun _ => v) = n^U.length*v := by
  induction U with
  | nil => simp [sum]
  | cons z U ih =>
    rw [sum,ih,← Nat.add_mul,Nat.add_sub_of_le le,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (n^U.length) n,Nat.mul_assoc]

theorem mono (n m : Nat) (U : List α) {f g : List α → Nat}
    (h : ∀ W, W ⊆ U → f W ≤ g W) : sum n m U f ≤ sum n m U g := by
  induction U generalizing f g with
  | nil => exact h [] (fun _ i => i)
  | cons z U ih =>
    rw [sum,sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun _ sub => h _ (List.cons_subset_cons _ sub))))
      (Nat.mul_le_mul_left _ (ih (fun _ sub => h _ (fun _ i => List.mem_cons_of_mem _ (sub i)))))

noncomputable def chance (n m : Nat) (U : List α) (P : List α → Prop) :=
  sum n m U (fun W => bit (P W))

def Met (X W : List α) := ∃ i, i ∈ W ∧ i ∈ X

theorem split (n m : Nat) (U : List α) (P : List α → Prop) (z : α) :
    chance n m (z::U) P = m*chance n m U (fun W => P (z::W)) + (n-m)*chance n m U P :=
  rfl

theorem miss [DecidableEq α] (le : m ≤ n) (U X : List α)
    (P : List α → Prop) (up : ∀ V W, V ⊆ W → P V → P W) :
    chance n m U (fun W => P W ∧ ¬Met X W) *
      (n + m*(U.filter fun x => X.contains x).length) ≤ chance n m U P*n := by
  induction U generalizing P with
  | nil => simp [chance,sum];exact Nat.mul_le_mul_right _ (bit_le And.left)
  | cons z U ih =>
    let f := fun W => P W ∧ ¬Met X W
    let g := fun W => P (z::W)
    let d := (U.filter fun x => X.contains x).length
    rw [split,split n m U P]
    by_cases hz : z ∈ X
    · have zero : chance n m U (fun W => P (z::W) ∧ ¬Met X (z::W)) = 0 := by
        have all : (fun W => bit (P (z::W) ∧ ¬Met X (z::W))) = fun _ => 0 := by
          funext W
          have k : Met X (z::W) := ⟨z,List.mem_cons_self,hz⟩
          simp [bit,k]
        rw [chance,all,const le,Nat.mul_zero]
      rw [zero,Nat.mul_zero,Nat.zero_add,List.filter_cons_of_pos (by simpa),List.length_cons,
        Nat.mul_succ,← Nat.add_assoc]
      have bound : (n-m)*(n+m*d+m) ≤ n*(n+m*d) := by
        rw [Nat.mul_add (n-m) (n+m*d),Nat.mul_comm _ m]
        have a := Nat.mul_le_mul_left m (show n-m ≤ n+m*d by omega)
        have e : (n-m)*(n+m*d)+m*(n+m*d) = n*(n+m*d) := by
          rw [← Nat.add_mul,Nat.sub_add_cancel le]
        omega
      have inc : chance n m U P ≤ chance n m U g :=
        mono _ _ _ (fun W _ => bit_le (up W (z::W) (fun _ h => List.mem_cons_of_mem _ h)))
      change (n-m)*chance n m U f*(n+m*d+m) ≤ (m*chance n m U g+(n-m)*chance n m U P)*n
      rw [Nat.mul_comm (n-m),Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
      rw [Nat.mul_left_comm,← Nat.mul_assoc n]
      have lower : n*chance n m U P ≤ m*chance n m U g+(n-m)*chance n m U P := by
        apply Nat.le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left m inc) _)
        rw [← Nat.add_mul,Nat.add_sub_of_le le];exact Nat.le_refl _
      rw [Nat.mul_assoc n]
      exact Nat.le_trans (Nat.mul_le_mul_left n (ih P up)) (by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ lower)
    have eq : (fun W => P (z::W) ∧ ¬Met X (z::W)) = fun W => g W ∧ ¬Met X W := by
      funext W;unfold g Met;simp [hz]
    rw [eq,List.filter_cons_of_neg (by simpa),Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc,Nat.mul_assoc (n-m),Nat.mul_assoc m _ n,Nat.mul_assoc (n-m) _ n]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih g (fun _ _ h => up _ _ (List.cons_subset_cons _ h))))
      (Nat.mul_le_mul_left _ (ih P up))
end SubsetFT.Draw.Lottery
