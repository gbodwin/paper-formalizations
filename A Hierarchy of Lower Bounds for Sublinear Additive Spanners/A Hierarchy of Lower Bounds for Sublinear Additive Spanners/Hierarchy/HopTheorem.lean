import Mathlib.Tactic.FieldSimp
import Hierarchy.HopFamily
import Hierarchy.HopPad
import Hierarchy.Scale

/-! Hopset lower bound. Charge a hop to its exceptional queries instead
of expanding short hops first. For depth k, each oriented hop has at most
2^k exceptions. Every other hop increases bonus by at most 2^k plus r
times its backwards weight. -/
set_option autoImplicit false
namespace Hierarchy.Hop
open Filter Fintype
variable {r k m h n : ℕ} {ε α : ℝ}

theorem scaled (hα : α < exponent (k+1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2 ≤ r → (r:ℝ)+2 ≤ (n:ℝ)^η →
      ∃ G : Weighted (Fin n), ∀ H β ε, ((Finset.card H) : ℝ) ≤ (n:ℝ)^α →
        G.Hopset H β ε → 2*((r:ℝ)^(k+1)) ≤ (r:ℝ)*ε*distance r k + 2*(2:ℝ)^k*β := by
  obtain ⟨a,ha,ha'⟩ := exists_between hα
  obtain ⟨h,hh,he⟩ := scale_choice ha'
  have hc : 0 < cost (2*h+3) k := by
    have e : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    unfold cost; exact Nat.mul_pos (by omega) (by omega)
  have he' : a*cost (2*h+3) k < demand (2*h) k := by
    rw [show cost (2*h+3) k = 2*cost h k by unfold cost; ring,
      show demand (2*h) k = 2*demand h k by unfold demand; ring]
    push_cast; linarith
  obtain ⟨η,hη,hround⟩ := round_scale hc (by unfold demand; positivity)
    (show 0 < overhead (2*h+3) k by unfold overhead; omega) he'
  refine ⟨η,hη,?_⟩
  filter_upwards [hround,eventually_ge_atTop (1:ℕ),
    (power_growth (sub_pos.mpr ha)).eventually (eventually_gt_atTop (2*(2:ℝ)^k))] with n hn hn' hs
  intro r hr hu
  obtain ⟨m,hv,hq,hl⟩ := hn
  have hm := hl (r+2) (by push_cast;exact hu)
  obtain ⟨P,Q,V,fp,fq,fv,⟨B⟩,_,lo,hi,hg⟩ := family hh hr hm
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have : Nonempty V := card_pos_iff.mp (mp.trans_le lo)
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin]; exact hi.trans hv)
  refine ⟨B.weighted.pad ι,?_⟩
  intro H β ε hH hop
  obtain ⟨E,hE,u⟩ := B.weighted.shrink ι hop
  have hn0 : 0 < (n : ℝ) := by positivity
  have small : E.card*(2*2^k) < card Q := by
    have h : (E.card : ℝ)*(2*(2:ℝ)^k) < (card Q : ℝ) := by
      calc
        _ ≤ (n:ℝ)^α*(2*(2:ℝ)^k) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hE).trans hH) (by positivity)
        _ < (n:ℝ)^α*(n:ℝ)^(a-α) := mul_lt_mul_of_pos_left hs (by positivity)
        _ = (n:ℝ)^a := by rw [← Real.rpow_add hn0,add_sub_cancel]
        _ ≤ _ := hq.trans (by exact_mod_cast hg)
    exact_mod_cast h
  simpa using B.finite (by positivity) small u

theorem choose_r (k : ℕ) (he : 0 < ε) (he' : (2*(k:ℝ)+1)*ε ≤ 1/2) :
    ∃ r : ℕ, 2 ≤ r ∧ (r:ℝ) ≤ 1/ε ∧ 1/(2*(2*(k:ℝ)+1)*ε) ≤ r ∧
      (r:ℝ)*ε*distance r k ≤ (r:ℝ)^(k+1) := by
  let x := 1/((2*(k:ℝ)+1)*ε)
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr (by linarith)
  let r := ⌊x⌋₊
  have hl : (r:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hr : 2 ≤ r := Nat.le_floor (by push_cast;exact hx)
  have h1 : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have h2 : x < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : 1/(2*(2*(k:ℝ)+1)*ε) = x/2 := by unfold x; field_simp
  refine ⟨r,hr,hl.trans ((div_le_div_iff₀ (by positivity) he).mpr (by nlinarith)),
    by linarith,?_⟩
  have h4 : (r:ℝ)*((2*(k:ℝ)+1)*ε) ≤ 1 := (le_div_iff₀ (by positivity)).mp hl
  have h5 : (distance r k : ℝ) ≤ (2*(k:ℝ)+1)*(r:ℝ)^(k+1) := by
    unfold distance
    push_cast
    rw [pow_succ',← mul_assoc (2*(k:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  calc
    _ ≤ (r:ℝ)*ε*((2*(k:ℝ)+1)*(r:ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = ((r:ℝ)*((2*(k:ℝ)+1)*ε))*(r:ℝ)^(k+1) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h4

/-- Theorem 4.6, with the paper's positive integer K. -/
theorem theorem_4_6 {K : ℕ} (hK : 0 < K) (hα : α < exponent K) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      (2*(K:ℝ)-1)*ε ≤ 1/2 → 1/ε+2 ≤ (n:ℝ)^η →
      ∃ G : Weighted (Fin n), ∀ H β, ((Finset.card H):ℝ) ≤ (n:ℝ)^α →
        G.Hopset H β ε → (1/(4*(2*(K:ℝ)-1)*ε))^K ≤ (β:ℝ) := by
  cases K with
  | zero => omega
  | succ k =>
    obtain ⟨η,hη,hev⟩ := scaled hα
    refine ⟨η,hη,?_⟩
    filter_upwards [hev] with n hn
    intro ε he hs hu
    have e : 2*((k+1 : ℕ):ℝ)-1 = 2*(k:ℝ)+1 := by push_cast;ring
    rw [e] at hs ⊢
    obtain ⟨r,hr,hl,hb,hd⟩ := choose_r k he hs
    obtain ⟨G,hG⟩ := hn r hr (by linarith)
    refine ⟨G,?_⟩
    intro H β hH hop
    have hw := hG H β ε hH hop
    have h : (1/(2*(2*(k:ℝ)+1)*ε))^(k+1) ≤ 2*(2:ℝ)^k*β :=
      (pow_le_pow_left₀ (by positivity) hb (k+1)).trans (by linarith)
    rw [show 1/(4*(2*(k:ℝ)+1)*ε) = (1/(2*(2*(k:ℝ)+1)*ε))/2 by field_simp; ring,div_pow,pow_succ' (2:ℝ)]
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (β:ℝ)])
end Hierarchy.Hop
