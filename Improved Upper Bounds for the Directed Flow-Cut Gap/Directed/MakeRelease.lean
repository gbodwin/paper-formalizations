import Directed.MakeCopies
namespace Directed.Maker
open Finset Adaptive Fair
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {L : ℚ} {ρ : ℝ} {cmp : ℚ → ℚ → Bool} {m D : ℕ}

def leaves {X : Type} : Code X → ℕ
  | .emit _ => 1
  | .fork _ l r => leaves l + leaves r

theorem size {X : Type} (c : Code X) : leaves c ≤ 2^c.depth := by
  induction c with
  | emit => exact le_rfl
  | fork q l r il ir =>
    rw [leaves,Code.depth,pow_succ,mul_two]
    exact Nat.add_le_add (il.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
      (ir.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

def produce (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) (L : ℚ) (k : ℕ) :=
  copies (tree G cmp L) k

theorem produce_spec (hl : 1 ≤ L) (hu : (L:ℝ) ≤ Fintype.card V) (test : Test cmp ρ)
    (hd : Fintype.card V ≤ 2^D) (hp : 0 < ρ)
    (he : (Fintype.card V:ℝ)^3 < ρ^m) (C : ℕ) :
    let c := produce G cmp L (D*C)
    let d := Fair.height (Fintype.card V) D C
    ∃ p, Original G (L:ℝ) ρ p ∧ Printed G ρ (P0 G (L:ℝ)) univ (w0 (L:ℝ)) (1/(L:ℝ)) p ∧
      c.ok ∧ Fair.Exact (p.runs (D*C)) c ∧ Work c d ∧ c.depth ≤ d ∧ leaves c ≤ 2^d ∧
      (∀ t us, (metered t c).2 = .emit us →
        us.length = D*C ∧ ∀ u ∈ us, Program.Transversal G (L:ℝ) (univ \ u)) ∧
      c.val (fun us => if Fair.bad m D L ρ us then 1 else 0) ≤ 1/(Fintype.card V:ℝ)^C := by
  intro c d
  obtain ⟨p,r,pr,h⟩ := tree_spec G test (zero_lt_one.trans_le hl)
  have e : Matches c (p.runs (D*C)) d := h.copies_spec (D*C)
  obtain ⟨valid,fail⟩ := algorithm_two (by exact_mod_cast hl) hu hd hp he r C
  refine ⟨p,r,pr,e.ok,e.exact,e.work,e.depth,(size c).trans (Nat.pow_le_pow_right
    (by decide) e.depth),?_,?_⟩
  · intro t us eq
    exact e.sound (fun xs => xs.length = D*C ∧ ∀ u ∈ xs, Program.Transversal G (L:ℝ) (univ \ u))
      (runs_valid (p:=p) _ valid (D*C)) t us ((meter t c).1.symm.trans eq)
  · rw [e.same]
    exact fail
end Directed.Maker
