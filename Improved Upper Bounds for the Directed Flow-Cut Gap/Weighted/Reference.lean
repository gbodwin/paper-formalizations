import Weighted.Multicut
namespace Directed.Weighted
open Finset
variable {I V E : Type} [LinearOrder I] [Fintype I]
    [LinearOrder V] [Fintype V] [LinearOrder E] [Fintype E]

def reference (R : Finset (Finset I)) (c : I → ℚ) (hc : ∀ i, 0 ≤ c i)
    (round : (I → ℚ) → Plan (Finset I)) : Option ((I → ℚ) × Plan (Finset I)) :=
  let S := Rational.optimize (Rational.essential R) c hc
  if h : S.Nonempty then
    let w := Maker.select (S.image Prod.snd) (h.image _)
    some (w,round w)
  else none

theorem reference_spec {n C : ℕ} {R : Finset (Finset I)} {c : I → ℚ}
    (hc : ∀ i, 0 ≤ c i) (round : (I → ℚ) → Plan (Finset I))
    (h : ∀ w, (∀ i, 0 ≤ w i) → Covers R w → ∀ r s : ℚ,
      1 ≤ r → (n:ℚ) ≤ r^3 → 0 ≤ s → ∑ i, w i ≤ s^2 →
      Good C n (bound n) (round w) (Hits R) (Quality n c w r s)) :
    Approximates n C R c (reference R c hc round) := by
  unfold reference
  dsimp only
  by_cases p : (Rational.optimize (Rational.essential R) c hc).Nonempty
  · rw [dite_eq_left p]
    let S := Rational.optimize (Rational.essential R) c hc
    let w := Maker.select (S.image Prod.snd) (p.image _)
    have ow : ∃ f : ↥R → ℚ, Optimal c w f := by
      have t : w ∈ S.image Prod.snd := Maker.selected _ _
      obtain ⟨y,b,e⟩ := mem_image.mp t
      rw [← e]
      exact ⟨_,Rational.expand _ _ (Rational.sound _ _ hc b)⟩
    obtain ⟨f,o⟩ := ow
    refine ⟨⟨f,o⟩,fun r s hr hi hs hW => ?_⟩
    apply (h w o.2.1 o.2.2.1 r s hr hi hs hW).weaken
    intro X cheap Y y
    have a := flow_le_cut o.1 y
    rw [o.2.2.2] at a
    have m : 0 ≤ min r s := le_min (by linarith) hs
    exact cheap.trans (mul_le_mul_of_nonneg_right a (by positivity))
  · rw [dite_eq_right p]
    have q := p
    change ∅ ∈ R
    by_contra u
    obtain ⟨z,hz⟩ := (Rational.run_spec R c hc).1.mpr u
    exact q (image_nonempty.mp (show (Rational.run R c hc).1.Nonempty from ⟨z,hz⟩))

theorem vertex_reference (G : V → V → Prop) [DecidableRel G] (D : Finset (V × V))
    {c : V → ℚ} (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    Approximates (Fintype.card V) C (rows G D) c
      (reference (rows G D) c hc (fun w => vertex G c w C)) := by
  apply reference_spec
  intro w hw v r s hr hi hs hW
  exact (vertex_main G C hn hc hw hr hi hs hW).map (f:=id)
    (fun _ x => hit_of_cut (covers_iff.mp v) x) (fun _ _ x => x)

theorem edge_reference (g : Edge.Graph V E) (D : Finset (V × V))
    {c : E → ℚ} (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    Approximates (Fintype.card V) C (Edge.rows g D) c
      (reference (Edge.rows g D) c hc (fun w => edge g c w C)) := by
  apply reference_spec
  intro w hw v r s hr hi hs hW
  exact (edge_main g C hn hc hw hr hi hs hW).map (f:=id)
    (fun _ x => Edge.hit_of_cut (Edge.covers_iff.mp v) x) (fun _ _ x => x)
end Directed.Weighted
