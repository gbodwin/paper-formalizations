import Hierarchy.Fidelity
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Two literal obstructions in the pinned version. Neither disproves
the high-girth main bounds. -/
set_option autoImplicit false
namespace Hierarchy.Checks
open Filter
open scoped Classical

/-- Lemma 5.6 at i=0. Even the γ=1 instance asks for Ω(n²) vertices
in T. No fixed positive lower-bound constant is possible. -/
theorem too_many_terminals {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), (T.card : ℝ) < c*(n : ℝ)^2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (1/c))] with n hn
  intro T
  have h : 1 < (n : ℝ)*c := (div_lt_iff₀ hc).mp hn
  have h' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have ht : T.card ≤ n := by simpa using Finset.card_le_univ T
  exact lt_of_le_of_lt (by exact_mod_cast ht : (T.card : ℝ) ≤ n)
    (by nlinarith [mul_lt_mul_of_pos_right h h'])

/-- Path 0–1–2–3–4. -/
def line : SimpleGraph (Fin 5) where
  Adj a b := a.val+1 = b.val ∨ b.val+1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

theorem line_dist (x : Fin 5) : line.dist 0 x = x.val := by
  let f := fun i : ℕ => (⟨min i 4, by omega⟩ : Fin 5)
  have h : Walk line.Adj (f 0) (f x.val) x.val := by
    apply walk_line
    intro i hi
    left
    dsimp [f]; omega
  rw [show f x.val = x from Fin.ext (min_eq_left (by omega))] at h
  obtain ⟨p,hp⟩ := toMathlib h
  have hr : line.Reachable 0 x := ⟨p⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have l := (fromMathlib q).lower Fin.val (by intro a b e; change a.val+1 = b.val ∨ b.val+1 = a.val at e; omega)
  exact le_antisymm (hp ▸ SimpleGraph.dist_le p) (by simpa [hq] using l)

/-- V₁ = {0,3,4}, V₂ = {4} is a possible nested sample. At γ=1,
even retaining *all* edges cannot give the printed absolute bound 2. -/
theorem no_absolute_path_buying :
    let V₁ : Finset (Fin 5) := {0,3,4}
    let V₂ : Finset (Fin 5) := {4}
    3 ≤ line.egirth ∧ V₂ ⊆ V₁ ∧ 0 ∈ V₁ ∧ 3 ∈ V₁ ∧
      (∀ z ∈ V₂, line.dist 0 3 < line.dist 0 z) ∧
      ∀ H : SimpleGraph (Fin 5), H ≤ line → H.Reachable 0 3 → 2 < H.dist 0 3 := by
  refine ⟨SimpleGraph.three_le_egirth, by decide, by decide, by decide, ?_, ?_⟩
  · simp [line_dist]
  · intro H he hr
    exact lt_of_lt_of_le (by rw [line_dist]; decide : 2 < line.dist 0 3) (hr.dist_anti he)

end Hierarchy.Checks
