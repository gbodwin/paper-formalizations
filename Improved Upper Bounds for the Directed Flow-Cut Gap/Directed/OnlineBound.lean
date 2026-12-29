import Directed.OnlineDigits
namespace Directed.Online
open Maker Height Adaptive Finset Fair
variable {V X : Type} [Fintype V] [LinearOrder V]
    {G : V → V → Prop} [DecidableRel G] {P : Finset (Pair V)} {U : Finset V}
    {L B : ℚ} {r : ℕ} {w : Family V} {ρ : ℝ} {cmp : ℚ → ℚ → Bool}

theorem loop_bits (test : Test cmp ρ) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    (h : Ready L r B w) :
    FitsBits (branchBits (Fintype.card V) L) (loop G cmp r P U w B) := by
  induction r generalizing P U w B with
  | zero => trivial
  | succ r ih =>
    rw [loop]
    split
    next live =>
      let e := update G cmp P U w B
      have pick : Update G ρ P U (real w) B (real e.1) e.2 := update_spec test v hb
      obtain ⟨v',b'⟩ := pick.valid v hb
      have h' := h.step G cmp P U
      unfold Maker.draw
      apply (demand_bits L P live).chain
      intro j
      have nn : ∀ i, 0 ≤ e.1 j.val i := fun i => (Rat.cast_nonneg (K:=ℝ)).mp (v'.nn j i)
      apply (sampler_bits G j.val.1 (h'.light j.val) nn).chain
      intro t
      exact ih (v'.shrink (erase_subset _ _) sdiff_subset) b' h'
    trivial

theorem repeated_bits {b : ℕ} {c : Code X} (h : FitsBits b c) (k : ℕ) :
    FitsBits b (Maker.copies c k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Maker.copies]
    exact h.chain (fun _ => ih.chain (fun _ => trivial))

theorem branch_bound (G : V → V → Prop) [DecidableRel G] (hn : 0 < Fintype.card V)
    (hl : 0 < L) (C : ℕ) :
    FitsBits (branchBits (Fintype.card V) L) (algorithm G L C) := by
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 (L:ℝ) := by
    funext j x; simp [real,lift,w0]
  have v : OK G (initial G L) univ (real (fun _ _ => (1:ℚ)/L)) (((1:ℚ)/L:ℚ):ℝ) := by
    rw [he,initial_eq G hl,Rat.cast_div,Rat.cast_one]
    exact Adaptive.start (by positivity)
  have f := loop_bits (logarithmic_spec hn) v (by positivity) (begin_ready (initial G L) L)
  unfold algorithm produce tree
  exact (repeated_bits f _).chain (fun _ => trivial)
end Directed.Online
