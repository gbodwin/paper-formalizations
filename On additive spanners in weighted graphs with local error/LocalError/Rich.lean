import LocalError.Volume
import LocalError.Trim

namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] {N : Network V} {H K T : Finset (Sym2 V)}
    {μ : V → ℝ} {M C β g : ℝ}

def Rich (N : Network V) (H : Finset (Sym2 V)) (μ : V → ℝ) (M C β : ℝ) : Prop :=
  ∀ u v, N.G.Adj u v → s(u,v) ∉ H → ∀ W, N.w s(u,v) ≤ W → W ≤ M →
    ∃ A : Finset V, C ≤ ∑ x ∈ A, μ x ∧ ∀ x ∈ A, N.Route H u x (β*W)

omit [DecidableEq V] in
theorem Rich.mono (h : N.Rich H μ M C β) (hi : H ⊆ K) : N.Rich K μ M C β := by
  intro u v a e W hw hM
  obtain ⟨A,hA,ha⟩ := h u v a (fun h => e (hi h)) W hw hM
  exact ⟨A,hA,fun x hx => (ha x hx).mono hi⟩

theorem richZero (N : Network V) (T : Finset (Sym2 V)) (g : ℝ) :
    N.Rich T (N.mass T g) (N.weight T) g 0 := by
  intro u v _ _ W _ _
  refine ⟨{u},by simpa using N.mass_ge T g u,?_⟩
  intro x hx
  rw [mem_singleton.mp hx,zero_mul]
  exact refl _

variable [Fintype V]

/-- Budget at each vertex is at most d²g. Buy up to d light edges,
discarding those costing more than dg. The unscaled comparison tree
can be any connected spanning edge set, in particular a minimum tree. -/
theorem richOne (ht : N.Connected T) (hv : N.Valid T) (hg : 0 ≤ g) (d : ℕ) :
    ∃ H, N.Valid H ∧ T ⊆ H ∧ N.weight H ≤ N.weight T + Fintype.card V*d*(d*g) ∧
      N.Rich H (N.mass T g) (N.weight T) (d*g) 1 := by
  obtain ⟨B,hB,hc,hb⟩ := N.initLight d
  let E := B.filter (fun e => N.w e ≤ d*g)
  let H := T ∪ E
  have hE : N.Valid E := fun e he => hB e (mem_filter.mp he).1
  refine ⟨H,hv.union hE,subset_union_left,?_,?_⟩
  · apply (N.weight_union _ _).trans
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _e ∈ E, (d:ℝ)*g := sum_le_sum (fun _ h => (mem_filter.mp h).2)
      _ = (E.card : ℝ)*(d*g) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_filter_le B (fun e => N.w e ≤ d*g)).trans hc) (by positivity)
  intro u v a e W hw hM
  rw [one_mul]
  by_cases h : (d:ℝ)*g ≤ W
  · refine ⟨N.ball T u W,h.trans (ball_mass ht hg hM u),?_⟩
    exact fun _ hx => (mem_ball.mp hx).mono subset_union_left
  have hn : s(u,v) ∉ B := fun h' => e (mem_union_right _ (mem_filter.mpr
    ⟨h',hw.trans (le_of_not_ge h)⟩))
  obtain ⟨A,hA,ha⟩ := hb u v a hn
  refine ⟨A,?_,?_⟩
  · calc
      _ ≤ (A.card : ℝ)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hg
      _ = ∑ _x ∈ A, g := by simp
      _ ≤ _ := sum_le_sum (fun _ _ => N.mass_ge T g _)
  intro x hx
  obtain ⟨ax,ex,wx⟩ := ha x hx
  have w := wx.trans hw
  exact (step ax (mem_union_right _ (mem_filter.mpr ⟨ex,w.trans (le_of_not_ge h)⟩))).weaken w

end LocalError.Network
