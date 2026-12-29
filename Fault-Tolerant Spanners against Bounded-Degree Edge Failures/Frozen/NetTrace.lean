prelude
import Bilinear
namespace Sharp
open TraceBound LocalGraph JointCover
variable {n m H : Nat} {A : Mat n}

theorem iterate (big : Box A H) (m : Nat) (x : V n) :
    wt (fun z => power A m z x)*(n*n)^m ≤ H^m := by
  induction m with
  | zero =>
    have eq : wt (fun z => power A 0 z x) = mass (vs n) (hit x) := by
      apply Host.list_congr
      intro z _
      by_cases h : z = x <;> simp [TraceBound.power,sq,hit,h]
    rw [eq,Nat.pow_zero,Nat.pow_zero,Nat.mul_one];exact Fabric.oneHit (nd _) _
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((n*n)^m),← Nat.mul_assoc,Nat.mul_comm _ H]
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (operator big (fun z => power A m z x)))
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ ih

theorem trace (big : Box A H) (sym : Symm A) :
    (tr (power A (2*m))).natAbs * (n*n)^m ≤ n*H^m := by
  have eq (x : V n) : (power A (2*m) x x).natAbs = wt (fun z => power A m z x) := by
    rw [even m (symmetric sym m),← cast_wt,Int.natAbs_natCast]
    exact Host.list_congr fun z _ => congrArg sq (symmetric sym m x z)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (triangle _ _))
  rw [← mscale]
  apply Nat.le_trans (mono (z := fun _ => H^m) (fun x _ => by rw [eq];exact iterate big m x))
  rw [mconst,LocalGraph.size];exact Nat.le_refl _

def peak (A : Mat n) := Nat.max 1 <| ((net n).flatMap fun x =>
  (net n).map fun y => sq (form A x y)).foldl Nat.max 0
theorem peak_test (A : Mat n) : Test A (peak A) := by
  have h (l : List Nat) (a k : Nat) (ha : a ∈ l) : a ≤ l.foldl Nat.max k := by
    induction l generalizing k with
    | nil => contradiction
    | cons b l ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl|ha
      · have aux (l : List Nat) (k : Nat) : k ≤ l.foldl Nat.max k := by
          induction l generalizing k with
          | nil => exact Nat.le_refl _
          | cons b l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
        exact Nat.le_trans (Nat.le_max_right _ _) (aux _ _)
      · exact ih _ ha
  intro x hx y hy
  unfold peak
  exact Nat.le_trans (h _ _ _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩))
    (Nat.le_max_right _ _)
theorem peak_sum (A : Mat n) (m : Nat) :
    peak A ^ m ≤ 1 + mass (net n) (fun x => mass (net n) (fun y => sq (form A x y)^m)) := by
  have h (l : List Nat) (k : Nat) : (l.foldl Nat.max k)^m ≤ k^m + mass l (fun z => z^m) := by
    induction l generalizing k with
    | nil => simp
    | cons b l ih =>
      rw [List.foldl_cons,mcons]
      apply Nat.le_trans (ih _); change (max k b)^m + mass l (fun z => z^m) ≤ _
      by_cases he : k ≤ b
      · rw [Nat.max_eq_right he];omega
      · rw [Nat.max_eq_left (by omega : b ≤ k)];omega
  unfold peak
  let l := (net n).flatMap fun x => (net n).map fun y => sq (form A x y)
  change (max 1 (l.foldl Nat.max 0))^m ≤ _
  by_cases he : l.foldl Nat.max 0 ≤ 1
  · rw [Nat.max_eq_left he,Nat.one_pow];omega
  rw [Nat.max_eq_right (by omega : 1 ≤ l.foldl Nat.max 0)]
  apply Nat.le_trans (h l 0)
  simp only [l,mjoin,Fabric.mapMass]
  exact Nat.add_le_add_right (Nat.le_trans (Nat.pow_le_pow_left (by decide : 0 ≤ 1) m)
    (Nat.le_of_eq (Nat.one_pow m))) _
end Sharp
