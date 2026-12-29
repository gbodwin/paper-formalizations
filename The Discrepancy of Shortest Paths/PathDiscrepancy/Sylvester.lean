import PathDiscrepancy.Hadamard
/-! Existence of the normalized sign matrices used on pp. 32 and 39.
Duplicate the upper half and reverse the lower right signs. -/
namespace PathDiscrepancy.Hadamard
open Finset

def extend (n : ℕ) (H : ℕ → ℕ → Bool) (i j : ℕ) :=
  if i < n then if j < n then H i j else H i (j-n)
  else if j < n then H (i-n) j else !(H (i-n) (j-n))

theorem double_sum {n : ℕ} {H : ℕ → ℕ → Bool}
    (j k : ℕ) :
    (∑ i ∈ range (n+n), entry (extend n H) i j * entry (extend n H) i k) =
    (∑ i ∈ range n, entry H i (if j < n then j else j-n) *
      entry H i (if k < n then k else k-n)) +
    (if (j < n ↔ k < n) then (1:ℤ) else -1) *
    (∑ i ∈ range n, entry H i (if j < n then j else j-n) *
      entry H i (if k < n then k else k-n)) := by
  rw [sum_range_add,mul_sum]
  congr 1
  · refine sum_congr rfl (fun i hi => ?_)
    have a := mem_range.mp hi
    unfold entry extend
    split_ifs <;> simp_all
  refine sum_congr rfl (fun i _ => ?_)
  have a : ¬n+i < n := by omega
  by_cases u : j < n <;> by_cases v : k < n <;> simp [entry,extend,a,u,v]

theorem Normal.double {n : ℕ} {H : ℕ → ℕ → Bool} (h : Normal n H) :
    Normal (n+n) (extend n H) := by
  refine ⟨by have := h.pos; omega,?_,?_⟩
  · intro i hi
    by_cases a : i < n
    · simp [extend,a,h.pos,h.first i a]
    simp [extend,a,h.pos,h.first (i-n) (by omega)]
  intro j hj k hk
  rw [double_sum,h.orth _ (by split <;> omega) _ (by split <;> omega)]
  by_cases u : j < n <;> by_cases v : k < n
  · simp [u,v]
    split <;> omega
  · simp [u,v,show j ≠ k by omega]
    split <;> omega
  · simp [u,v,show j ≠ k by omega]
    split <;> omega
  have eq : j-n = k-n ↔ j = k := by omega
  simp [u,v,eq]
  split <;> omega

theorem powers (r : ℕ) : ∃ H, Normal (2^r) H := by
  induction r with
  | zero =>
    refine ⟨fun _ _ => true,by decide,fun _ _ => rfl,?_⟩
    intro j hj k hk
    have := show j = 0 by simpa using hj
    have := show k = 0 by simpa using hk
    subst j k
    simp [entry,sign]
  | succ r ih =>
    obtain ⟨H,h⟩ := ih
    rw [pow_succ,mul_two]
    exact ⟨_,h.double⟩

end PathDiscrepancy.Hadamard
