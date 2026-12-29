import SubsetFT.ConditionalSize
namespace SubsetFT.Draw.Lottery
variable {n m k : Nat} {X Y : Hit.V n}
abbrev population (n : Nat) := List.finRange n

theorem oneHit (pm : 0 < m) (le : m ≤ n) (budget : n ≤ 28*(m*k))
    (nd : X.Nodup) (size : k ≤ X.length) (P : Hit.V n → Prop)
    (up : ∀ V W, V ⊆ W → P V → P W) :
    chance n m (population n) P ≤ 29*chance n m (population n) (fun W => P W ∧ Met X W) := by
  let U := population n
  let d := (U.filter fun x => X.contains x).length
  let missP := fun W => P W ∧ ¬Met X W
  let hitP := fun W => P W ∧ Met X W
  have len : k ≤ d := Nat.le_trans size (nd.length_le_of_subset (fun i h =>
    List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr h⟩))
  have b : n ≤ 28*(m*d) := Nat.le_trans budget (Nat.mul_le_mul_left 28 (Nat.mul_le_mul_left m len))
  have lo := Nat.mul_le_mul_left (chance n m U missP) b
  rw [Nat.mul_left_comm _ 28] at lo
  have hi : chance n m U missP*(n+m*d) ≤ chance n m U P*n := miss le U X P up
  rw [Nat.mul_add] at hi
  have eq : chance n m U P = chance n m U missP+chance n m U hitP := by
    have e : (fun W => bit (P W)) = fun W => bit (missP W)+bit (hitP W) := by
      funext W; by_cases g : Met X W <;> simp [bit,missP,hitP,g] <;> grind
    unfold chance
    rw [e,add]
  rw [eq,Nat.add_mul] at hi
  change chance n m U P ≤ 29*chance n m U hitP
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

/-- For the paper's single independent sample, no independence of the two
window events is needed. Keep only samples of size at most 6m. -/
theorem twoHits (pm : 0 < m) (le : m ≤ n) (budget : n ≤ 28*(m*k))
    (nd : X.Nodup) (size : k ≤ X.length) (ny : Y.Nodup) (sy : k ≤ Y.length) :
    n^n ≤ 1682*chance n m (population n) (fun W => Done [X,Y] W ∧ W.length ≤ 6*m) := by
  have a := oneHit pm le budget nd size (fun _ => True) (by simp)
  have e : chance n m (population n) (fun _ => True) = n^n := by
    unfold chance
    rw [show (fun _ : Hit.V n => bit True) = fun _ => 1 by funext;simp [bit],const le]
    simp [population]
  rw [e,show (fun W => True ∧ Met X W) = Met X by simp] at a
  have b := oneHit pm le budget ny sy (Met X) (by
    rintro _ _ sub ⟨x,h,g⟩; exact ⟨_,sub h,g⟩)
  have eq : (fun W => Met X W ∧ Met Y W) = Done [X,Y] := by
    funext W;apply propext;simp [Done]
  rw [eq] at b
  have c := discard le pm (population n) (List.length_finRange) [X,Y] (by simp)
  omega

variable {α : Type}
theorem average (le : m ≤ n) (pn : 0 < n) (E : List α)
    (P : α → Hit.V n → Prop) [∀ e W, Decidable (P e W)]
    (hit : ∀ e, e ∈ E → n^n ≤ 1682*chance n m (population n) (P e))
    (K : Nat) (count : ∀ W, (E.filter fun e => decide (P e W)).length ≤ K) :
    E.length ≤ 1682*K := by
  let U := population n
  have lower : n^n*E.length ≤ 1682*sum n m U
      (fun W => (E.filter fun e => decide (P e W)).length) := by
    clear count
    induction E with
    | nil => rw [List.length_nil,Nat.mul_zero]; exact Nat.zero_le _
    | cons e E ih =>
      have eq : (fun W => ((e::E).filter fun x => decide (P x W)).length) =
          fun W => bit (P e W)+(E.filter fun x => decide (P x W)).length := by
        funext W; by_cases h : P e W <;> simp [bit,h,Nat.add_comm]
      rw [eq,add,Nat.mul_add,List.length_cons,Nat.mul_succ,Nat.add_comm (n^n*_)]
      exact Nat.add_le_add (hit _ List.mem_cons_self) (ih (fun _ g => hit _ (List.mem_cons_of_mem _ g)))
  have hi := mono n m U (f:=fun W => (E.filter fun e => decide (P e W)).length)
    (g:=fun _ => K) (fun W _ => count W)
  rw [const le,show U.length = n from List.length_finRange] at hi
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pn (n:=n))
  rw [Nat.mul_left_comm _ 1682]
  exact Nat.le_trans lower (Nat.mul_le_mul_left _ hi)
end SubsetFT.Draw.Lottery
