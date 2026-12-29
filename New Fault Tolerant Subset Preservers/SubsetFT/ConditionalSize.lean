import SubsetFT.WindowMass
namespace SubsetFT.Draw.Lottery
variable {α : Type} {n m : Nat}
def Done (D : List (List α)) (W : List α) := ∀ X, X ∈ D → Met X W
noncomputable def moment (n m : Nat) (U : List α) (P : List α → Prop) :=
  sum n m U (fun W => bit (P W)*W.length)

theorem step (n m : Nat) (U : List α) (z : α) (P : List α → Prop) :
    moment n m (z::U) P =
      m*(moment n m U (fun W => P (z::W))+chance n m U (fun W => P (z::W))) +
      (n-m)*moment n m U P := by
  unfold moment chance
  rw [sum,← add]
  simp only [List.length_cons,Nat.mul_succ]

/-- A successful sample needs at most one certificate vertex per window.
In the include branch any window newly hit can be removed. -/
theorem conditioned [DecidableEq α] (le : m ≤ n) (U : List α) (D : List (List α)) :
    n * moment n m U (Done D) ≤ (m*U.length + n*D.length)*chance n m U (Done D) := by
  induction U generalizing D with
  | nil => simp [moment,sum]
  | cons z U ih =>
    let T := D.filter fun X => !X.contains z
    have eq : (fun W => Done D (z::W)) = Done T := by
      funext W
      apply propext
      constructor
      · intro h X hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        obtain ⟨i,hi,g⟩ := h X a
        rcases List.mem_cons.mp hi with rfl|k
        · simp [g] at b
        exact ⟨_,k,g⟩
      intro h X hx
      by_cases hz : z ∈ X
      · exact ⟨z,List.mem_cons_self,hz⟩
      obtain ⟨i,a,b⟩ := h X (List.mem_filter.mpr ⟨hx,by simp [hz]⟩)
      exact ⟨i,List.mem_cons_of_mem _ a,b⟩
    rw [step,split,eq,List.length_cons,Nat.mul_succ]
    let c := m*U.length+n*D.length
    rw [show m*U.length+m+n*D.length = c+m by unfold c;omega]
    by_cases same : T = D
    · rw [same,Nat.mul_add m (moment _ _ _ _),Nat.add_right_comm (m*moment _ _ _ _),← Nat.add_mul,Nat.add_sub_of_le le,
        ← Nat.add_mul,Nat.add_sub_of_le le,Nat.mul_add n,Nat.add_mul c m,
        Nat.mul_left_comm c n,Nat.mul_left_comm m n]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih D)) (Nat.le_refl _)
    have lt : T.length < D.length := by
      have sub : T.Sublist D := List.filter_sublist
      exact Nat.lt_of_le_of_ne sub.length_le (fun h => same (sub.eq_of_length h))
    have cap : m*U.length+n*T.length+n ≤ c+m := by
      have z := Nat.mul_le_mul_left n lt
      rw [Nat.mul_succ] at z
      unfold c;omega
    rw [Nat.mul_add n (m*_),(Nat.mul_add (c+m)),Nat.mul_left_comm n m,
      Nat.mul_left_comm n (n-m),Nat.mul_left_comm (c+m) m,Nat.mul_left_comm (c+m) (n-m)]
    refine Nat.add_le_add (Nat.mul_le_mul_left m ?_) (Nat.mul_le_mul_left (n-m) ?_)
    · rw [Nat.mul_add]
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
      rw [Nat.add_mul]
      exact Nat.add_le_add (ih T) (Nat.le_refl _)
    exact Nat.le_trans (ih D) (Nat.mul_le_mul_right _ (Nat.le_add_right c m))

theorem discard [DecidableEq α] (le : m ≤ n) (pm : 0 < m)
    (U : List α) (len : U.length = n) (D : List (List α)) (hD : D.length ≤ 2) :
    chance n m U (Done D) ≤
      2*chance n m U (fun W => Done D W ∧ W.length ≤ 6*m) := by
  have pn : 0 < n := by omega
  have h := conditioned le U D
  rw [len,Nat.mul_comm m n,← Nat.mul_add,Nat.mul_assoc] at h
  have l := Nat.le_of_mul_le_mul_left h pn
  have k := Nat.le_trans l (Nat.mul_le_mul_right _ (show m+D.length ≤ 3*m by omega))
  have a : 6*m*chance n m U (Done D) ≤
      6*m*chance n m U (fun W => Done D W ∧ W.length ≤ 6*m) + moment n m U (Done D) := by
    unfold chance moment
    rw [← mult,← mult,← add]
    apply mono
    intro W _
    by_cases hit : Done D W
    · by_cases b : W.length ≤ 6*m <;> simp [bit,hit,b] <;> omega
    simp [bit,hit]
  rw [Nat.mul_assoc] at k
  rw [Nat.mul_assoc,Nat.mul_assoc] at a
  apply Nat.le_of_mul_le_mul_left _ pm
  rw [Nat.mul_left_comm m 2]
  omega
end SubsetFT.Draw.Lottery
