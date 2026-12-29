import SubsetFT.Bernoulli
namespace SubsetFT.Draw
variable {α β : Type} {U : List α} {L : Nat}

theorem mean (h : 0 < L) (U : List α) :
    mass L U List.length * L = L^U.length * U.length := by
  induction U with
  | nil => simp [mass]
  | cons z U ih =>
    rw [mass,show (fun W : List α => (z::W).length) = (fun W => W.length+1) from rfl,
      addMass,constMass h,Nat.mul_one,Nat.add_right_comm,
      Nat.add_comm _ ((L-1)*_),← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h,
      Nat.add_mul,Nat.mul_assoc,ih,List.length_cons,Nat.pow_succ,Nat.mul_succ (L^U.length*L),
      Nat.mul_left_comm L,Nat.mul_assoc (L^U.length)]

theorem change {P Q : List α → Prop} (hit : Happens U L P)
    (imp : ∀ W, P W → Q W) : Happens U L Q :=
  Nat.le_trans hit (Nat.mul_le_mul_left 2 (mono L U (fun W _ => bit_le (imp W))))

theorem many (D : List β) (P : β → List α → Prop)
    [∀ e W, Decidable (P e W)] (hit : ∀ e, e ∈ D → Happens U L (P e)) :
    L^U.length*D.length ≤ 2*mass L U (fun W => (D.filter (fun e => decide (P e W))).length) := by
  induction D with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero];exact Nat.zero_le _
  | cons e D ih =>
    have a := hit e List.mem_cons_self
    have b := ih (fun _ he => hit _ (List.mem_cons_of_mem _ he))
    have eq : (fun W => ((e::D).filter (fun x => decide (P x W))).length) =
        (fun W => bit (P e W)+(D.filter (fun x => decide (P x W))).length) := by
      funext W;by_cases k : P e W <;> simp [bit,k,Nat.add_comm]
    rw [eq,addMass,Nat.mul_add,List.length_cons,Nat.mul_succ]
    unfold Happens at a
    omega

theorem bill [DecidableEq β] (h : 0 < L) (D : List β) (nd : D.Nodup)
    (B : α → List β) (cap : ∀ z, z ∈ U → (B z).length ≤ 2*U.length)
    (hit : ∀ e, e ∈ D → Happens U L (fun W => e ∈ W.flatMap B)) :
    D.length * L ≤ 4*U.length*U.length := by
  have a := many D (fun e W => e ∈ W.flatMap B) hit
  have b : mass L U (fun W => (D.filter (fun e => decide (e ∈ W.flatMap B))).length) ≤
      mass L U (fun W => (2*U.length)*W.length) := by
    apply mono
    intro W sub
    apply Nat.le_trans (show (D.filter (fun e => decide (e ∈ W.flatMap B))).length ≤
        (W.flatMap B).length from (nd.sublist List.filter_sublist).length_le_of_subset
        (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2))
    rw [List.length_flatMap,Nat.mul_comm]
    apply Directed.sumBound
    exact fun z hz => cap z (sub hz)
  rw [scaleMass] at b
  have c := Nat.mul_le_mul_right L (Nat.le_trans a (Nat.mul_le_mul_left 2 b))
  rw [Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_assoc (2*U.length),mean h] at c
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos h (n:=U.length))
  exact Nat.le_trans c (Nat.le_of_eq (by rw [show 4 = 2*2 by rfl];ac_rfl))
end SubsetFT.Draw
