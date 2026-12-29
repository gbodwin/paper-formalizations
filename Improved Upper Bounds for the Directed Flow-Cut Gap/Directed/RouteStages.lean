import Directed.RouteGrid
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Height
inductive Stage (G : V → V → Prop) [DecidableRel G] (U : Finset V) (a b : V) (y : Potential.Row V → ℚ) :
    ℕ → (V × V → ℚ) → ℚ → Prop where
  | initial : Stage G U a b y 0 (flow G U y) (goal G a y)
  | next {k f R} (prev : Stage G U a b y k f R) (r : 0 < R) :
      Stage G U a b y (k+1) (debit f (links b (pick G a b f)) (cut f (links b (pick G a b f)) R)) (R-cut f (links b (pick G a b f)) R)

theorem stages {y : Potential.Row V → ℚ} {k : ℕ}
    (v : LP.Dual (matrix G U b) cost y) (s : ∀ i, Small k (y i)) (a : V) :
    let m := spanBits (Fintype.card V) k
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^m ∧ ∀ j f R, Stage G U a b y j f R →
      Fund G U a b f R ∧ (∀ e, scaled m D (f e)) ∧ (0 ≤ R → scaled m D R) ∧
      (0 < R → j + (arcs f).card ≤ Fintype.card V^2) := by
  intro m
  obtain ⟨D,h,l,z⟩ := scaled_start v s a
  refine ⟨D,h,l,?_⟩
  intro j f R e
  induction e with
  | initial =>
    refine ⟨funded v,fun i => z (some i),fun hp => ?_,fun _ => ?_⟩
    · simpa only [start,max_eq_left hp] using z none
    rw [zero_add]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod,sq])
  | @next j f R prev r ih =>
    obtain ⟨ok,all,sc,num⟩ := ih
    obtain ⟨nd,_,_,pos,src⟩ := picked ok r
    obtain ⟨_,g,d⟩ := reduce ok r nd pos src
    let S := links b (pick G a b f)
    let t := cut f S R
    have ct : scaled m D t := by
      have hit : t ∈ insert R (S.image f) := min'_mem _ _
      rcases mem_insert.mp hit with eq|q
      · rw [eq]; exact sc r.le
      obtain ⟨i,_,hi⟩ := mem_image.mp q
      rw [← hi]; exact all _
    refine ⟨g,?_,fun n => (sc r.le).sub ct (sub_nonneg.mp n),?_⟩
    · intro i
      apply (all i).sub _ (sub_nonneg.mp (g.nn i))
      split
      · exact ct
      exact ⟨0,Nat.zero_le _,by simp⟩
    intro n
    rcases d with eq|d
    · exact ((sub_pos.mp n).ne eq.symm).elim
    exact (by have e := num r; omega)
end Directed.Routes
