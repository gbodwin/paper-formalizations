import Steiner211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Real Filter
variable {k : ℕ}
theorem polyLayers {δ : ℝ} (hδ : 0<δ) (A p : ℝ) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, R≤l ∧ 4*(l:ℝ)+4≤(log n)^(|p|+1+1) ∧
      A*(log n)^p+1≤δ*l := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (eventually_ge_atTop 12),t.eventually (eventually_ge_atTop (R:ℝ)),
    t.eventually (eventually_ge_atTop ((|A|+1)/δ))] with n x y z
  change (12:ℝ)≤log n at x
  change (R:ℝ)≤log n at y
  change (|A|+1)/δ≤log n at z
  let l := ⌈(log n)^(|p|+1)⌉₊
  have q : 1≤log n := by linarith
  have a : 1≤(log n)^|p| := one_le_rpow q (abs_nonneg p)
  have b : (log n)^(|p|+1)≤l := Nat.le_ceil _
  have c : (l:ℝ)<(log n)^(|p|+1)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [rpow_add_one (by positivity : log n≠0)] at b c
  refine ⟨l,?_,?_,?_⟩
  · exact_mod_cast (show (R:ℝ)≤l by nlinarith)
  · rw [rpow_add_one (by positivity : log n≠0),rpow_add_one (by positivity : log n≠0)]
    have j : 1≤(log n)^|p| *log n := one_le_mul_of_one_le_of_one_le a q
    nlinarith
  have j := mul_le_mul (le_abs_self A)
    (rpow_le_rpow_of_exponent_le q (le_abs_self p)) (by positivity) (abs_nonneg A)
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp z) (by positivity : 0≤(log n)^|p|)
  nlinarith [mul_le_mul_of_nonneg_left b hδ.le]

theorem polylog211 (hk : 0<k) {c : ℝ} (hc : c<2/(k:ℝ)^power (k+1))
    (A p : ℝ) (D : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d+c*(d:ℝ)^power (k+1)+A*(log n)^p) →
      let b := (n:ℝ)^exponent (k+1)*exp (-(C*√(log n*log (log n))))
      Hard n f b ∧ ∀ m, (∀ G : Graph (Fin n), ∃ H : Steiner.Net n m,
        Steiner.Approximates G H f) → b ≤ (Steiner.budget n m:ℝ) := by
  obtain ⟨δ,hδ,hslack⟩ := slack hk hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp hslack
  refine ⟨(27*buffer k^2+1)*√(|p|+1+1),by positivity,?_⟩
  filter_upwards [rate211 k (by linarith [abs_nonneg p] : 1≤|p|+1+1),
    polyLayers hδ A p (max (max R D) 2),eventually_ge_atTop 1] with n hn hl ne
  obtain ⟨l,hr,hu,he⟩ := hl
  let r := 2*l-1
  have lr : l≤r := by unfold r;omega
  have ht := Nat.le_self_pow hk.ne' r
  have hd : D ≤ length r k := by
    unfold length
    exact (show D ≤ r^k by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have herr := he.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast lr.trans ht : (l:ℝ)≤(r:ℝ)^k) hδ.le)
  intro f h
  have eq : dist l 1 k=length r k := by
    unfold dist length r;rw [Nat.sub_add_cancel (by omega)];ring
  have z := hR r (by omega)
  have j := h (length r k) hd
  have gap : f (dist l 1 k)+1<((dist l 1 k+2*(2*l-1)^k:ℕ):ℝ) := by
    rw [eq];change f (length r k)+1<((length r k+2*r^k:ℕ):ℝ)
    push_cast;linarith
  exact ⟨hn _ (by omega) hu f (by linarith),
    fun _ g => Steiner.threshold ne (hn _ (by omega) hu (fun i => f i+1) gap) g⟩

end Tower
end
