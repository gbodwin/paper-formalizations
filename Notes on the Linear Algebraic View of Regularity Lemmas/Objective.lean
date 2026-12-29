import Selector
namespace Reduction
open Sketch Notes Certified Finset
variable {n : ℕ}

/-- Empty sides score zero by total division. -/
noncomputable def score (D : Q n n) (p : Pair (V n)) :=
  |rect (embed D) p.1 p.2| / Real.sqrt ((p.1.card : ℝ) * p.2.card)

theorem box_energy (S T : Finset (V n)) :
    (g n n).dot (box S T) (box S T) = (S.card:ℝ) * T.card := by
  rw [dot_box]
  unfold rect
  calc
    _ = ∑ _x ∈ S, ∑ _y ∈ T, (1:ℝ) := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      simp [box,hx,hy]
    _ = _ := by simp

theorem score_eq (D : Q n n) (p : Pair (V n)) :
    F (embed (line D (qbox p.1 p.2))) = score D p := by
  let M := qbox p.1 p.2
  have hp : (g n n).dot (embed D) (embed (line D M)) =
      (g n n).dot (embed (line D M)) (embed (line D M)) := projected (fun _ => p) D
  apply (sq_eq_sq₀ ((g n n).size_nn _) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [Geometry.size_sq,← hp,Geometry.comm,line,embed_smul,Geometry.scale,
      Rat.cast_div,dot_cast,dot_cast,Geometry.comm _ (embed D)]
  unfold M
  rw [embed_box,box_energy,dot_box,div_pow,sq_abs,Real.sq_sqrt (by positivity)]
  ring

theorem score_le (D : Q n n) (p : Pair (V n)) : score D p ≤ topCut 1 (embed D) := by
  rw [← score_eq]
  have hp := projected (fun _ => p) D
  refine le_csSup (Geometry.bounded _ _ _ _) ⟨_,?_,hp,rfl⟩
  change Cut 1 (embed (line D (qbox p.1 p.2)))
  rw [line,embed_smul,embed_box]
  exact cut_one _ _ _

theorem score_attained (D : Q n n) : ∃ p, topCut 1 (embed D) = score D p := by
  rw [(oracle_spec D 1).2.2.2]
  unfold oracle
  rcases (scan_spec D 1 (tuples n n 1) 0 0).2.1 with h | ⟨L,hL,h⟩
  · refine ⟨(∅,∅),?_⟩
    rw [h,embed_zero]
    simp [score,F,Geometry.size,Geometry.zero_left]
  · obtain ⟨hl,hr⟩ := mem_tuples.mp hL
    obtain ⟨M,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨S,T,rfl⟩ := mem_rects.mp (hr M (by simp))
    exact ⟨(S,T),by rw [h]; simpa [fit] using score_eq D (S,T)⟩

theorem oracle_iff (s : Select n) (C : ℚ) :
    Correct s C ↔ ∀ D p, score D p ≤ (C:ℝ) * score D (s D) := by
  constructor
  · intro hs D p
    rw [← score_eq D (s D)]
    exact (score_le D p).trans (hs D)
  · intro h D
    obtain ⟨p,hp⟩ := score_attained D
    rw [hp,project,direction,score_eq]
    exact h D p
end Reduction
