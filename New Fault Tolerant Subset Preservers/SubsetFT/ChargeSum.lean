import SubsetFT.FaultBands
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

theorem twice (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  have aux : ∀ u v : Nat, u ≤ v → 2*u*v ≤ u*u+v*v := by
    intro u v l
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm d u]
    omega
  rcases Nat.le_total a b with l|l
  · exact aux a b l
  rw [Nat.add_comm, Nat.mul_assoc,Nat.mul_comm a b,← Nat.mul_assoc]
  exact aux b a l

variable {I : Type} {D : I → Edges n} {L' : I → Nat} {C : Nat}

theorem mixed (J : List I) (a : Nat)
    (h : ∀ i, i ∈ J → (D i).length^2 ≤ C * L' i) :
    2*a*(J.flatMap D).length ≤ J.length*(a*a) + C*(J.map L').sum := by
  induction J with
  | nil => simp
  | cons i J ih =>
    have u := h i List.mem_cons_self
    rw [Nat.pow_two] at u
    have v := twice a (D i).length
    have z := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.length_append,Nat.mul_add,List.length_cons,
      Nat.succ_mul J.length,List.map_cons,List.sum_cons,Nat.mul_add C]
    omega

theorem cauchy (J : List I) (h : ∀ i, i ∈ J → (D i).length^2 ≤ C * L' i) :
    (J.flatMap D).length^2 ≤ J.length*(C*(J.map L').sum) := by
  induction J with
  | nil => simp
  | cons i J ih =>
    have hi := h i List.mem_cons_self
    have h' := fun j (hj : j ∈ J) => h j (List.mem_cons_of_mem i hj)
    have m := mixed J (D i).length h'
    have u := Nat.mul_le_mul_left J.length hi
    have z := ih h'
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,
      List.sum_cons,Nat.succ_mul,Nat.mul_add C,Nat.mul_add J.length,Nat.pow_two,
      Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (J.flatMap D).length (D i).length]
    rw [Nat.pow_two] at hi u z
    rw [Nat.mul_assoc] at m
    omega

def part (f : Fin n → Nat) (X : Hit.V n) (i : Nat) := X.filter fun x => f x == i

theorem volume (f : Fin n → Nat) (X : Hit.V n) (r : Nat) :
    ((List.range r).map fun i => (part f X i).length).sum =
      (X.filter fun x => decide (f x < r)).length := by
  induction r with
  | zero => simp; induction X with
    | nil => rfl
    | cons _ _ hi => exact hi
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,
      List.sum_singleton]
    clear ih
    induction X with
    | nil => simp [part]
    | cons x X hi =>
      unfold part at *
      rcases Nat.lt_trichotomy (f x) r with l|l|l
      · simp [l,Nat.ne_of_lt l,Nat.lt_succ_of_lt l,← hi];omega
      · simp [l,← hi];omega
      · simp [Nat.not_lt_of_ge (Nat.le_of_lt l),Nat.ne_of_gt l,Nat.not_lt_of_ge l,hi]
end SubsetFT.Costs
