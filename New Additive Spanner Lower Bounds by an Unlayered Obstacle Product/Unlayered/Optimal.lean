import Unlayered.Reassign
namespace Unlayered.LP
open Inner Finset
noncomputable section
variable {r c i : ℤ} {w : Var → ℝ} {b : ℝ}

theorem select (hi : Valid c i)
    (hu : ∀ j k, w j ≠ 0 → w k ≠ 0 → j = k) (s : Bool) :
    ∃ j, Valid c j ∧ ∀ k ∈ indices c, w (s,k) ≠ 0 → k = j := by
  by_cases h : ∃ j ∈ indices c, w (s,j) ≠ 0
  · obtain ⟨j,hj,hw⟩ := h
    exact ⟨j,mem_Icc.mp hj,fun _ _ hx => (Prod.mk.inj (hu _ _ hx hw)).2⟩
  exact ⟨i,hi,fun k hk hx => False.elim (h ⟨k,hk,hx⟩)⟩

theorem evaluate {j : ℤ} {s : Bool} (hj : Valid c j)
    (h : ∀ k ∈ indices c, w (s,k) ≠ 0 → k = j) (f : Var → ℝ) :
    dot (indices c) (fun k => w (s,k)) (fun k => f (s,k)) = w (s,j)*f (s,j) := by
  apply sum_eq_single_of_mem j (show j ∈ indices c from mem_Icc.mpr hj)
  intro k hk hne
  simp [show w (s,k) = 0 by by_contra hw;exact hne (h k hk hw)]

/-- Proposition 12, with the individual supports of Propositions 17 and 18. -/
theorem proposition12 (hr : 2*c ≤ r) (hi : Valid c i) (hf : ∃ w, feasible r c i b w) :
    ∃ w, optimal r c i b w ∧ ∃ j k, Valid c j ∧ Valid c k ∧
      (∀ l ∈ indices c, w (true,l) ≠ 0 → l = j) ∧
      (∀ l ∈ indices c, w (false,l) ≠ 0 → l = k) ∧
      w (true,j)*qx r c i (true,j) + w (false,k)*qx r c i (false,k) = b ∧
      dot (domain c) w (fun q => (qy c i q : ℝ)) =
        w (true,j)*qy c i (true,j) + w (false,k)*qy c i (false,k) := by
  obtain ⟨w,hw,hu⟩ := sparse_solution hr hi hf
  obtain ⟨j,hj,h₁⟩ := select hi hu true
  obtain ⟨k,hk,h₂⟩ := select hi hu false
  have hh (f : Var → ℝ) : dot (domain c) w f = w (true,j)*f (true,j) + w (false,k)*f (false,k) :=
    (split w f).trans (congrArg₂ (· + ·) (evaluate hj h₁ f) (evaluate hk h₂ f))
  exact ⟨w,hw,j,k,hj,hk,h₁,h₂,(hh (fun q => (qx r c i q : ℝ))).symm.trans hw.1.2,hh _⟩

end
end Unlayered.LP
