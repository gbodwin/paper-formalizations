import OnlineReachabilityPreservers.SeparatorMerge

/-! A separator inequality for two independently chosen subfamilies.
Only their support budgets must fit side by side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C M B v q u r a b : ℕ}

theorem gain_nonneg (a : ℕ) : 0 ≤ gain a := by unfold gain; positivity

theorem loss (strict : weight a + weight b + 2*(C : ℚ)*gain v < weight M) :
    a+b < M ∧ gain (min a b) + 2*(C : ℚ)*gain v < 2*((M : ℚ)-a-b) := by
  have high : weight (a+b) + gain (min a b) + 2*(C : ℚ)*gain v < weight M :=
    lt_of_le_of_lt (add_le_add_left (deficit_min _ _) _) strict
  have lt : a+b < M := by
    by_contra! ge
    have nonneg := mul_nonneg (show (0 : ℚ) ≤ 2*C by positivity) (gain_nonneg v)
    linarith [mono ge,gain_nonneg (min a b)]
  have inc := (change_bound lt.le).2
  rw [Nat.cast_add] at inc
  exact ⟨lt,by linarith⟩

/-- Arbitrary incidence subsets of the half maximizer may overlap.
The separate vertex and path counts must fit the two budget pairs. -/
theorem Minimum.separate {rows : Family n p} (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    {S T : Finset (Fin p × Fin n)}
    (sl : S ⊆ pieceIncidences rows univ) (tr : T ⊆ pieceIncidences rows univ)
    (sv : (S.image Prod.snd).card ≤ v) (sq : (S.image Prod.fst).card ≤ q)
    (tu : (T.image Prod.snd).card ≤ u) (rr : (T.image Prod.fst).card ≤ r)
    (vn : v+u = n) (qp : q+r = p) (left : 0 < v+q) (right : 0 < u+r) :
    S.card + T.card < mass rows ∧
    gain (min S.card T.card) + 2*(C : ℚ)*gain (min (v+q) (u+r)) <
       2*((mass rows : ℚ)-S.card-T.card) := by
  obtain ⟨x,xs,xf,xb⟩ := h.offer ss legal sl sv sq (by omega)
  obtain ⟨y,ys,yf,yb⟩ := h.offer ss legal tr tu rr (by omega)
  have le : (mass x : ℚ) + mass y ≤ B := by
    exact_mod_cast merge h.full vn.le qp.le xs xf ys yf
  have sums := slot_gain (v+q) (u+r)
  rw [show v+q+(u+r) = n+p by omega] at sums
  have pay : (mass x + slots (v+q)) + (mass y + slots (u+r)) + gain (min (v+q) (u+r))
      ≤ (B : ℚ)+slots (n+p) := by linarith
  apply loss
  refine lt_of_le_of_lt ?_ h.bad
  have fee := mul_le_mul_of_nonneg_left pay (show (0 : ℚ) ≤ 2*C by positivity)
  linarith

end OnlineReachabilityPreservers.Comparison.Separator
