import MLWAS.Bridge
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


variable [Fintype V] {P Q : Finset (V × V)} {D : ℝ} {R : Finset V}

def root4 (k : ℕ) : ℝ := Real.sqrt (Real.sqrt k)

theorem half_root {a b : ℕ} (h : 16*a ≤ b) : 2*root4 a ≤ root4 b := by
  have e : 16*(a:ℝ) ≤ b := by exact_mod_cast h
  have u : 4*Real.sqrt a ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact e
  unfold root4
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact u

/-- Explicit external interface for the d-light, prefix/suffix and sampling
    analysis of [3], amplified to leave at most 1/16 of the demands.
    This is a hypothesis, not a global assumption and not a claim that the pseudocode
    has already been verified. -/
structure Stage (G : Graph V) (D : ℝ) (P Q : Finset (V × V))
    (H : Edges V) (R : Finset V) : Prop where
  sub : H ⊆ G.E
  remaining : Q ⊆ P
  shrink : 16*Q.card ≤ P.card
  hit : ∀ e ∈ P, e ∉ Q → SampleHit G H R e.1 e.2
  cost : (H.card:ℝ) ≤ D * Fintype.card V * root4 P.card
  sample : Real.sqrt R.card ≤ D * root4 P.card

def AhmedEtAlPreparation (G : Graph V) (D : ℝ) :=
  ∀ P : Finset (V × V), P.Nonempty → ∃ Q H R, Stage G D P Q H R

inductive Rounds (G : Graph V) (D : ℝ) : Finset (V × V) → Edges V → Prop
  | done : Rounds G D ∅ ∅
  | next {P Q : Finset (V × V)} {H F : Edges V} {R : Finset V} :
    Stage G D P Q H R → Rounds G D Q F → Rounds G D P (H ∪ solve G R ∪ F)

theorem build_rounds (h : AhmedEtAlPreparation G D) (P : Finset (V × V)) :
    ∃ F, Rounds G D P F := by
  rcases P.eq_empty_or_nonempty with e|ne
  · subst P; exact ⟨_,.done⟩
  obtain ⟨Q,H,R,stage⟩ := h P ne
  have lt : Q.card < P.card := by
    have := stage.shrink
    have := card_pos.mpr ne
    omega
  obtain ⟨F,r⟩ := build_rounds h Q
  exact ⟨_,.next stage r⟩
termination_by P.card

theorem rounds_spec (hd : 0 ≤ D) (hw : 1 ≤ G.W) (r : Rounds G D P F) :
    F ⊆ G.E ∧ (∀ e ∈ P, Covers G F (6*G.W) e.1 e.2) ∧
    (F.card:ℝ) ≤ 50*D*Fintype.card V*G.W*root4 P.card := by
  induction r with
  | done => simp [root4]
  | @next P Q H F R stage _ ih =>
    obtain ⟨sp,sz⟩ := subsetwise G R
    refine ⟨union_subset (union_subset stage.sub sp.1) ih.1,?_,?_⟩
    · intro e he
      by_cases q : e ∈ Q
      · exact (ih.2.1 e q).mono subset_union_right
      exact (sample_substitution stage.sub (stage.hit e he q)).1.mono subset_union_left
    · have n : (H ∪ solve G R ∪ F).card ≤ H.card + (solve G R).card + F.card :=
        (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
      apply (Nat.cast_le.mpr n).trans
      rw [Nat.cast_add,Nat.cast_add]
      have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
      have a := mul_le_mul_of_nonneg_left w
        (show 0 ≤ D*Fintype.card V*root4 P.card by unfold root4; positivity)
      have b := mul_le_mul_of_nonneg_left stage.sample
        (show 0 ≤ 24*(Fintype.card V:ℝ)*G.W by positivity)
      have c := mul_le_mul_of_nonneg_left (half_root stage.shrink)
        (show 0 ≤ 25*D*Fintype.card V*G.W by positivity)
      linarith [stage.cost,ih.2.2]

end
end MLWAS
