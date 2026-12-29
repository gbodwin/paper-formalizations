import WeightedAdditive.CenterNear
import WeightedAdditive.ExactCost
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

/-- No uniform positive multiple of omitted edges times degree lower-bounds new
near-connections, even at the specified square root of the source count. -/
theorem nearFailure (C cutoff : ℕ) :
    ∃ m d k : ℕ, cutoff < m ∧ 0 < d ∧
      let U' := N m d k
      let S := sources m d k
      let F := kept m d k
      let Q := graph m d k
      #S = d^2 ∧ Connected Q ∧ Initialized Q F d ∧
      (s : U') ∈ S ∧ (t : U') ∈ S ∧
      ¬ Can Q F s t (dist Q s t + 4*Q.W) ∧
      ∃ A Z, Path Q F s t (dist Q s t) (m+2) A Z ∧ #(A \ F) = m+2 ∧
        C * #(fresh Q F (F ∪ A) S) < #(A \ F)*d := by
  let m := 14*C+cutoff+1
  let d := m+3
  let k := d^2-2
  have sqr : 3 ≤ d^2 := by unfold d; exact le_trans (by omega : 3 ≤ m+3) (Nat.le_self_pow (by decide) _)
  have hk : 0 < k := by unfold k; omega
  obtain ⟨A,Z,p,no⟩ := path (m := m) (d := d) (k := k)
  have eq := p.exactCost (tight_dist _ _ _)
  refine ⟨m,d,k,by unfold m; omega,by unfold d; omega,?_,connected hk,legitimate le_rfl,
    by simp [sources],by simp [sources],no,A,Z,p,eq,?_⟩
  · rw [sizeS]
    unfold k
    omega
  rw [eq]
  have upper := (count A).trans (show 2*(6+5*(m+1)+2*d) ≤ 14*d by unfold d; omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C upper)
  rw [← mul_assoc,mul_comm C 14]
  exact Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by unfold d; omega)


end WA.NearExample
