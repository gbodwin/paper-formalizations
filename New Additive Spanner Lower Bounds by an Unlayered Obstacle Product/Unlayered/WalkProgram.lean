import Unlayered.Optimal
namespace Unlayered.LP
open Inner Finset SimpleGraph
noncomputable section
variable {r c i : ℤ} {V : Type*} {G : SimpleGraph V} {x y : V → ℤ} {s t : V}

def addOne (q : Var) (w : Var → ℝ) (j : Var) := w j + if j = q then 1 else 0

theorem shift {q : Var} (h : q ∈ domain c) (w f : Var → ℝ) :
    dot (domain c) (addOne q w) f = dot (domain c) w f + f q := by
  simp [dot,addOne,add_mul,sum_add_distrib,ite_mul,h]

theorem name {a b : ℤ} (h : Step r c a b) :
    ∃ q ∈ domain c, qx r c i q = a - X r c i ∧ qy c i q = b - Y c i := by
  obtain ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨(true,j),(domain_iff _).mpr hj,rfl,rfl⟩
  · exact ⟨(false,j),(domain_iff _).mpr hj,rfl,rfl⟩

theorem count_steps (hg : Uses G x y r c) (p : G.Walk s t) (i : ℤ) :
    ∃ w : Var → ℝ, (∀ j, ∃ k : ℕ, w j = k) ∧
      dot (domain c) w (fun q => (qx r c i q : ℝ)) =
        ((x t-x s-p.length*X r c i : ℤ) : ℝ) ∧
      dot (domain c) w (fun q => (qy c i q : ℝ)) =
        ((y t-y s-p.length*Y c i : ℤ) : ℝ) := by
  induction p with
  | nil => exact ⟨fun _ => 0,fun _ => ⟨0,by simp⟩,by simp [dot],by simp [dot]⟩
  | @cons s u t e p ih =>
    obtain ⟨q,hq,hx,hy⟩ := name (i := i) (hg e)
    obtain ⟨w,hw,ha,hb⟩ := ih
    refine ⟨addOne q w,?_,?_,?_⟩
    · intro j
      obtain ⟨k,hk⟩ := hw j
      unfold addOne
      split
      · exact ⟨k+1,by rw [Nat.cast_add,Nat.cast_one,hk]⟩
      · exact ⟨k,by rw [add_zero,hk]⟩
    · rw [shift hq,hx,ha,Walk.length_cons]
      push_cast;ring
    · rw [shift hq,hy,hb,Walk.length_cons]
      push_cast;ring

/-- The signed edges of an actual walk give a feasible point of LP1.
An optimum exists and its objective dominates the vertical deviation. -/
theorem dominates (hr : 2*c ≤ r) (hi : Valid c i) (hg : Uses G x y r c) (p : G.Walk s t) :
    ∃ v, optimal r c i ((x t-x s-p.length*X r c i : ℤ) : ℝ) v ∧
      ((y t-y s-p.length*Y c i : ℤ) : ℝ) ≤ dot (domain c) v (fun q => (qy c i q : ℝ)) ∧
      ∀ j k, v j ≠ 0 → v k ≠ 0 → j = k := by
  obtain ⟨w,hw,hx,hy⟩ := count_steps hg p i
  have hf : feasible r c i ((x t-x s-p.length*X r c i : ℤ) : ℝ) w := by
    refine ⟨?_,hx⟩
    intro j _
    obtain ⟨k,hk⟩ := hw j
    rw [hk];positivity
  obtain ⟨v,hv,hu⟩ := sparse_solution hr hi ⟨_,hf⟩
  exact ⟨v,hv,hy.ge.trans (hv.2 w hf),hu⟩

end
end Unlayered.LP
