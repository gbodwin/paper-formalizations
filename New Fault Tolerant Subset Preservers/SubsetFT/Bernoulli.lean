import SubsetFT.DagSix
namespace SubsetFT.Draw
variable {α : Type} {U : List α} {L : Nat}

/-- The sum over independent draws with one include ticket and L-1 skip
tickets per candidate. Each of the L^|U| elementary outcomes has equal mass. -/
def mass (L : Nat) : List α → (List α → Nat) → Nat
| [], f => f []
| z::U, f => mass L U (fun W => f (z::W)) + (L-1)*mass L U f

theorem constMass (h : 0 < L) (U : List α) (v : Nat) :
    mass L U (fun _ => v) = L^U.length*v := by
  induction U with
  | nil => simp [mass]
  | cons z U ih =>
    rw [mass,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm (L^U.length) L,Nat.mul_assoc]
    rw [Nat.add_comm _ ((L-1)*_),← Nat.succ_mul (L-1),Nat.succ_eq_add_one,Nat.sub_add_cancel h]

theorem addMass (L : Nat) (U : List α) (f g : List α → Nat) :
    mass L U (fun W => f W+g W) = mass L U f+mass L U g := by
  induction U generalizing f g with
  | nil => rfl
  | cons z U ih =>
    simp only [mass,ih (fun W => f (z::W)) (fun W => g (z::W)),ih f g,Nat.mul_add]
    omega

theorem scaleMass (L : Nat) (U : List α) (c : Nat) (f : List α → Nat) :
    mass L U (fun W => c*f W) = c*mass L U f := by
  induction U generalizing f with
  | nil => rfl
  | cons z U ih =>
    rw [mass,mass,ih f,ih (fun W => f (z::W)),Nat.mul_add c,Nat.mul_left_comm (L-1)]

theorem mono (L : Nat) (U : List α) {f g : List α → Nat}
    (h : ∀ W, W ⊆ U → f W ≤ g W) : mass L U f ≤ mass L U g := by
  induction U generalizing f g with
  | nil => exact h [] (fun _ i => i)
  | cons z U ih =>
    rw [mass,mass]
    exact Nat.add_le_add (ih (fun _ sub => h _ (List.cons_subset_cons _ sub)))
      (Nat.mul_le_mul_left _ (ih (fun _ sub => h _ (fun _ i => List.mem_cons_of_mem _ (sub i)))))

open Classical in
noncomputable def bit (p : Prop) := if p then 1 else 0

theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit;split <;> split <;> first | omega | contradiction | grind

theorem miss (h : 0 < L) (U : List α) (P : α → Prop) [DecidablePred P] :
    mass L U (fun W => bit (∀ z, z ∈ W → ¬P z)) *
      (L+(U.filter (fun z => decide (P z))).length) ≤ L^U.length*L := by
  induction U with
  | nil => simp [mass,bit]
  | cons z U ih =>
    let d := (U.filter (fun z => decide (P z))).length
    let m := mass L U (fun W => bit (∀ z, z ∈ W → ¬P z))
    rw [mass,List.length_cons,Nat.pow_succ,Nat.mul_comm (L^U.length),Nat.mul_assoc]
    have upper := Nat.mul_le_mul_left L ih
    by_cases hz : P z
    · have zero : (fun W : List α => bit (∀ x, x ∈ z::W → ¬P x)) = fun _ => 0 := by
        funext W;simp [bit,hz]
      rw [zero,constMass h,Nat.mul_zero,Nat.zero_add,List.filter_cons_of_pos (by simp [hz]),
        List.length_cons,← Nat.add_assoc]
      apply Nat.le_trans _ upper
      change (L-1)*m*(L+d+1) ≤ L*(m*(L+d))
      rw [Nat.mul_comm (L-1) m,Nat.mul_assoc,Nat.mul_left_comm L m]
      apply Nat.mul_le_mul_left
      have e : (L-1)*(L+d)+(L+d) = L*(L+d) := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
      rw [Nat.mul_succ];omega
    have same : (fun W : List α => bit (∀ x, x ∈ z::W → ¬P x)) =
        (fun W => bit (∀ x, x ∈ W → ¬P x)) := by
      funext W;simp [hz]
    rw [same,List.filter_cons_of_neg (by simp [hz]),Nat.add_comm _ ((L-1)*_),← Nat.succ_mul (L-1),Nat.succ_eq_add_one,
      Nat.sub_add_cancel h,Nat.mul_assoc]
    exact upper

def Happens (U : List α) (L : Nat) (P : List α → Prop) :=
  L^U.length ≤ 2*mass L U (fun W => bit (P W))

theorem certain (h : 0 < L) (U : List α) {P : List α → Prop}
    (ok : ∀ W, P W) : Happens U L P := by
  unfold Happens
  have eq : (fun W => bit (P W)) = fun _ => 1 := by funext W;simp [bit,ok]
  rw [eq,constMass h];omega

theorem half (h : 0 < L) (U V : List α) (nd : V.Nodup) (sub : V ⊆ U)
    (long : L ≤ V.length) {P : List α → Prop}
    (ok : ∀ z, z ∈ V → ∀ W, z ∈ W → P W) : Happens U L P := by
  classical
  let avoid := fun W : List α => bit (∀ z, z ∈ W → z ∉ V)
  let hit := fun W => bit (P W)
  let D := U.filter fun z => decide (z ∈ V)
  have count : L ≤ D.length := Nat.le_trans long (nd.length_le_of_subset
    (fun z hz => List.mem_filter.mpr ⟨sub hz,decide_eq_true hz⟩))
  have cap : mass L U avoid*(L+L) ≤ L^U.length*L :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left count _))
      (miss h U (fun z => z ∈ V))
  rw [Nat.mul_add,← Nat.add_mul] at cap
  have bound := Nat.le_of_mul_le_mul_right cap h
  have total : mass L U (fun _ => 1) ≤ mass L U avoid + mass L U hit := by
    rw [← addMass]
    apply mono
    intro W _
    by_cases no : ∀ z, z ∈ W → z ∉ V
    · unfold avoid bit;rw [ite_eq_left no];omega
    have yes : P W := Classical.byContradiction (fun bad => no (fun z hz hv => bad (ok z hv W hz)))
    simp [hit,bit,yes]
  rw [constMass h] at total
  change L^U.length ≤ 2*mass L U hit
  omega
end SubsetFT.Draw
