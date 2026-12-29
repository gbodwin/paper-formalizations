import Directed.Round
namespace Directed.Witness
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N m D : ℕ} {ρ : K}

def loss (m D : ℕ) (ρ : K) := (768:K)*m*(D+1:K)^2*4^m*ρ
def factor (m D : ℕ) (ρ : K) := (1+loss m D ρ)*(32*4^m)^3

theorem factor_one (m D : ℕ) (hp : 0 < ρ) : 1 ≤ factor m D ρ := by
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_nonneg_right (by unfold loss; positivity)
  · exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))

theorem algebra {n L y h r z t : K}
    (hn : 0 ≤ n) (hl : 0 < L) (hy : 0 ≤ y) (hh : 0 < h) (hr : 0 < r)
    (hz : 0 ≤ z) (ht : 1 ≤ t) (hd : L ≤ t*h) (hb : h^3 ≤ n*r^2)
    (hc : y*(h*r) ≤ z*n*L) :
    y^2 ≤ (n/L)^3*((1+z)*t^3)^2 := by
  have ht0 := zero_lt_one.trans_le ht
  have e : L^5 ≤ t^6 * h^2 * (n*r^2) := calc
    _ ≤ (t*h)^5 := pow_le_pow_left₀ hl.le hd _
    _ = t^5*h^2*h^3 := by ring
    _ ≤ _ := by gcongr; first | exact ht | decide
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (h*r)^2 by positivity)
  calc
    _ = (y*(h*r))^2 * L^3 := by ring
    _ ≤ ((1+z)*n*L)^2 * L^3 := by
      gcongr ?_^2 * _
      exact hc.trans (by gcongr; linarith)
    _ = (1+z)^2*n^2*L^5 := by ring
    _ ≤ (1+z)^2*n^2*(t^6*h^2*(n*r^2)) := by gcongr
    _ = _ := by ring

/-- Finite directed long-path transversal. No demand-count, distinct-path,
acyclicity, or unit-cost solver hypotheses are imposed. -/
theorem nine [FloorSemiring K] (hD : N ≤ 2^D) (hp : 0 < ρ)
    (hρ : (N:K)^3 < ρ^m) : Nine N (factor m D ρ) := by
  classical
  intro V i G L hn hl hlN
  let A := (4:K)^m
  let n : K := Fintype.card V
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have ht : 1 ≤ 32*A := by linarith
  have hz : 0 ≤ loss m D ρ := by unfold loss; positivity
  have hl' := zero_lt_one.trans_le hl
  have hn' : 0 < n := hl'.trans_le hlN
  by_cases small : L^3 ≤ n*(32*A)^3
  · refine ⟨univ,?_,?_⟩
    · intro a b h l p
      have e := h _ p
      cases l with
      | nil => simp at e; exact (hl'.not_ge e).elim
      | cons x l => exact ⟨x,by simp,mem_univ _⟩
    · rw [card_univ,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      change n^2 * L^3 ≤ n^3 * ((1+loss m D ρ)*(32*A)^3)^2
      have e : (32*A)^3 ≤ ((1+loss m D ρ)*(32*A)^3)^2 := by
        apply le_trans _ (le_self_pow₀ (factor_one m D hp) (by decide : 2 ≠ 0))
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      calc
        _ ≤ n^2*(n*(32*A)^3) := by gcongr
        _ = n^3*(32*A)^3 := by ring
        _ ≤ _ := by gcongr
  obtain ⟨h,hh,hhn,h3,hd,hsm,hL⟩ := dimensions ha hl hlN (lt_of_not_ge small)
  obtain ⟨r,hr,hrh,hb,hb'⟩ := balance hh hhn h3
  let T := A*(1/L)
  let F := 96*T*n*(D+1:K)*ρ / (h*r*(1/L)^2)
  have hf : 0 < F := by unfold F T; positivity
  have cfg : Settings (Fintype.card V) h r D (1/L) T ρ F :=
    ⟨by positivity,hp,hf,hsm,hL,hn.trans hD,hh,hhn.trans (hn.trans hD),hr,hrh,hb,
      div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨Y,hy,hc⟩ := long_cut G hl cfg (m := m) le_rfl (lt_of_le_of_lt (by gcongr) hρ)
  refine ⟨Y,hy,algebra hn'.le hl' (by positivity) (by positivity) (by positivity) hz ht hd hb' ?_⟩
  refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:K) ≤ h*r)).trans_eq ?_
  change _ = loss m D ρ*n*L
  unfold F T A loss
  field_simp
  ring
end Directed.Witness
