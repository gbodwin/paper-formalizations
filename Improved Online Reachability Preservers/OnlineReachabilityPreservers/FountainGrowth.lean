import OnlineReachabilityPreservers.FountainCount
import OnlineReachabilityPreservers.LocalFrozenCleaning
import OnlineReachabilityPreservers.DistinctPathBudgets

/-! The count can exceed any fixed multiple of the mass, even at large
values of both averages. The regular component alone provides a witness. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {u m D H M k : ℕ}

theorem room (big : 9*(D+1) ≤ u) (many : (8*u).factorial ≤ m) :
    9*(D+1)*u*u ≤ m := by
  have a : u ≤ u.factorial := Nat.self_le_factorial _
  have b := Nat.factorial_le (show u+2 ≤ 8*u by omega)
  rw [Nat.factorial_succ,Nat.factorial_succ] at b
  have left : 9*(D+1)*u*u ≤ (u+1+1)*((u+1)*u.factorial) := by
    rw [mul_assoc]
    gcongr <;> omega
  exact left.trans (b.trans many)

theorem growth (pos : 0 < m) (large : 22 ≤ u) (many : 9*(D+1)*u*u ≤ m)
    (demand : 11*H ≤ 8*u) (mass' : M = 18*m+4 + m*(8*u)) :
    H*max (size m m) (count m m) ≤ M ∧
    m*(8*u) ≤ M ∧ M ≤ 9*(m*u) ∧
    0 < M/count m m ∧ D*M < m*(m/(M/count m m)) := by
  have low : m*(8*u) ≤ M := by omega
  have high : M ≤ 9*(m*u) := by
    have add : 22*m ≤ m*u := by rw [mul_comm]; gcongr
    rw [mul_left_comm] at low
    rw [mul_left_comm m 8] at mass'
    omega
  have density : H*max (size m m) (count m m) ≤ M := by
    rw [mul_comm]
    refine le_trans ?_ low
    have a : max (size m m) (count m m) ≤ m*11 := by unfold size count; omega
    exact (Nat.mul_le_mul_right H a).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ demand))
  have B : count m m ≤ M := by
    unfold count
    omega
  have hp : 0 < count m m := by unfold count; omega
  have L := Nat.div_pos B hp
  have short : M/count m m ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hp
    refine (Nat.mul_div_le M (count m m)).trans (high.trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold count; omega)
  refine ⟨density,low,high,L,?_⟩
  have enough : 9*(D+1)*u ≤ m/(M/count m m) :=
    (Nat.le_div_iff_mul_le L).mpr ((Nat.mul_le_mul_left _ short).trans many)
  calc
    D*M ≤ D*(9*(m*u)) := Nat.mul_le_mul_left D high
    _ = m*(9*D*u) := by ring
    _ < m*(9*(D+1)*u) := by apply Nat.mul_lt_mul_of_pos_left _ pos; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left m enough

private theorem cap {b : ℕ} (pos : 0 < m) (lo : m*(8*u) ≤ M) (hi : M ≤ 9*(m*u))
    (range : 7*m ≤ b ∧ b ≤ 11*m) :
    (M:ℝ)/(4*(b:ℝ)) ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*(M:ℝ)/(b:ℝ) := by
  have bp : 0 < b := by omega
  have a := Nat.mul_le_mul_right u range.1
  have c := Nat.mul_le_mul_right u range.2
  rw [mul_left_comm m 8] at lo
  rw [mul_assoc] at a c
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    have h : M ≤ u*(4*b) := by rw [mul_left_comm,mul_comm u b]; omega
    exact_mod_cast h
  apply (le_div_iff₀ (by positivity)).mpr
  have h : u*b ≤ 4*M := by rw [mul_comm]; omega
  exact_mod_cast h

theorem witness (pos : 0 < m) (large : 22 ≤ u) (two : 2 ≤ k)
    (lo : m*(8*u) ≤ M) (hi : M ≤ 9*(m*u))
    (f : Fin m → List (Fin m)) (valid' : ∀ i, f i ≠ [] ∧ (f i).Nodup)
    (ok : BridgeFree (Before f) k) (len : ∀ i, (f i).length = 8*u)
    (regular : ∀ v, (occurrences (fun i => ((f i).take u).toFinset) v).card = u) :
    let g := fun i => (f i).take u
    Function.Injective g ∧ (∀ i, g i ≠ [] ∧ (g i).Nodup) ∧
      HalfBridgeFree (Before g) k ∧ M ≤ 9*(∑ i, (g i).length) ∧
      (∑ i, (g i).length) ≤ M ∧ frozenListCaps (size m m) (count m m) M g := by
  intro g
  have good : HalfBridgeFree (Before g) k :=
    localOrderAdmissible_of_sublist (half := true) (fun i => (valid' i).2)
      (fun i => List.take_sublist u (f i)) (fun _ le b => ((ok le).false b).elim)
  have nd (i) : (g i).Nodup := (valid' i).2.take
  have width (i) : (g i).length = u := by simp [g,len,Nat.min_eq_left (by omega : u ≤ 8*u)]
  have total' : (∑ i, (g i).length) = m*u := by simp [width]
  refine ⟨nontrivial_halfFree_paths_injective nd (fun i => by rw [width]; omega) two good,
    fun i => ⟨fun e => by have := width i; rw [e,List.length_nil] at this; omega,nd i⟩,
    good,by rwa [total'],?_,?_,?_⟩
  · rw [total']
    exact (Nat.mul_le_mul_left _ (show u ≤ 8*u by omega)).trans lo
  · intro v
    rw [show (occurrences (fun i => (g i).toFinset) v).card = u from regular v]
    exact cap pos lo hi (by unfold size; omega)
  intro i
  rw [width]
  exact cap pos lo hi (by unfold count; omega)

end OnlineReachabilityPreservers.Fountain
