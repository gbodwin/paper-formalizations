import Estimator

/-! A conditional executable reduction. No efficient selector is postulated. -/
namespace Reduction
open Sketch Notes Certified
variable {n : ℕ}
abbrev Select (n : ℕ) := Q n n → Pair (V n)
def direction (s : Select n) (D : Q n n) := qbox (s D).1 (s D).2
def project (s : Select n) (D : Q n n) := line D (direction s D)

/-- The selected rectangle has projection length at least the optimum divided
by C. This covers signed inputs, zero residuals and empty masks. -/
def Correct (s : Select n) (C : ℚ) :=
  ∀ D, topCut 1 (embed D) ≤ (C:ℝ) * F (embed (project s D))

theorem projected (s : Select n) (D : Q n n) :
    (g n n).dot (embed D) (embed (project s D)) =
    (g n n).dot (embed (project s D)) (embed (project s D)) := by
  simpa [fit,sweep,project] using fit_orth D 1 [direction s D] le_rfl

theorem project_small (s : Select n) (D : Q n n) :
    Carries 1 (project s D) [direction s D] := by
  refine ⟨le_rfl,List.forall_mem_cons.mpr ⟨mem_rects.mpr ⟨_,_,rfl⟩,by simp⟩,?_⟩
  intro K hk
  rw [project,line,embed_smul]
  exact K.smul_mem _ (hk _ (by simp))

def iterate (s : Select n) (A : Q n n) (r : ℚ) :
    ℕ → Q n n → List (Q n n) → Q n n × List (Q n n)
  | 0,B,L => (B,L)
  | fuel+1,B,L =>
    let P := project s (A-B)
    if dot P P ≤ r^2 * dot A A then (B,L)
    else iterate s A r fuel (B+P) (direction s (A-B)::L)

def run (s : Select n) (A : Q n n) (r : ℚ) := iterate s A r (⌊1/r^2⌋₊+1) 0 []

def Energy (A B : Q n n) (r : ℚ) (i : ℕ) :=
  i = 0 ∧ embed B = 0 ∨
    (g n n).dot (embed A - embed B) (embed A - embed B) +
    i * ((r:ℝ)^2 * (g n n).dot (embed A) (embed A)) < (g n n).dot (embed A) (embed A)

theorem invariant (s : Select n) (A : Q n n) {r : ℚ} (hr : 0 < (r:ℝ))
    (fuel : ℕ) (B : Q n n) (L : List (Q n n)) (hc : Carries L.length B L)
    (hf : 1/(r:ℝ)^2 ≤ ((L.length+fuel : ℕ):ℝ)) (hb : Energy A B r L.length) :
    let t := iterate s A r fuel B L
    Carries t.2.length t.1 t.2 ∧ (t.2.length:ℝ) < 1/(r:ℝ)^2 ∧
    F (embed (project s (A-t.1))) ≤ (r:ℝ) * F (embed A) := by
  induction fuel generalizing B L
  all_goals
    have hi : (L.length:ℝ) < 1/(r:ℝ)^2 := by
      rcases hb with ⟨hz,_⟩ | hl
      · simp [hz,sq_pos_of_pos hr]
      apply (lt_div_iff₀ (sq_pos_of_pos hr)).mpr
      by_contra! bad
      nlinarith [(g n n).nn (embed A - embed B),
        mul_le_mul_of_nonneg_right bad ((g n n).nn (embed A))]
  case zero => exact (not_le.mpr hi (by simpa using hf)).elim
  case succ fuel ih =>
    let P := project s (A-B)
    have test : dot P P ≤ r^2 * dot A A ↔
        (g n n).dot (embed P) (embed P) ≤ (r:ℝ)^2 * (g n n).dot (embed A) (embed A) := by
      rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,Rat.cast_pow,dot_cast,dot_cast]
    rw [iterate]
    split
    · next h =>
      refine ⟨hc,hi,?_⟩
      apply (sq_le_sq₀ ((g n n).size_nn _) (mul_nonneg hr.le ((g n n).size_nn _))).mp
      rw [mul_pow,Geometry.size_sq,Geometry.size_sq]
      exact test.mp h
    · next h =>
      refine ih (B+P) _ ?_ (by rw [List.length_cons,Nat.add_right_comm]; exact hf) ?_
      · have hh := project_small s (A-B)
        refine ⟨le_rfl,List.forall_mem_cons.mpr ⟨hh.2.1 _ (by simp),hc.2.1⟩,?_⟩
        intro K hk
        rw [embed_add]
        exact K.add_mem (hc.2.2 K (List.forall_mem_cons.mp hk).2)
          (hh.2.2 K (List.forall_mem_cons.mpr ⟨(List.forall_mem_cons.mp hk).1,by simp⟩))
      · have hp := (g n n).pyth (projected s (A-B))
        rw [embed_sub] at hp
        change (g n n).dot (embed A - embed B - embed P) (embed A - embed B - embed P) +
          (g n n).dot (embed P) (embed P) = _ at hp
        have hl := lt_of_not_ge (mt test.mpr h)
        apply Or.inr
        rw [List.length_cons,Nat.cast_succ,embed_add,← sub_sub]
        rcases hb with ⟨hz,he⟩ | hprev
        · simp only [he,sub_zero,hz,Nat.cast_zero] at hp ⊢
          linarith
        · linarith

theorem run_spec (s : Select n) (A : Q n n) {r : ℚ} (hr : 0 < r) :
    let t := run s A r
    Carries t.2.length t.1 t.2 ∧ (t.2.length:ℝ) < 1/(r:ℝ)^2 ∧
    F (embed (project s (A-t.1))) ≤ (r:ℝ) * F (embed A) := by
  refine invariant s A (by exact_mod_cast hr : 0 < (r:ℝ)) (⌊1/r^2⌋₊+1) 0 []
    ⟨le_rfl,by simp,fun K _ => by simp⟩ ?_ (.inl ⟨rfl,embed_zero⟩)
  simp only [List.length_nil,zero_add]
  have h : ((1/r^2 : ℚ):ℝ) ≤ ((⌊1/r^2⌋₊ + 1 : ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one,← Rat.cast_natCast (α := ℝ),← Rat.cast_one (α := ℝ),
      ← Rat.cast_add,Rat.cast_le]
    exact (Nat.lt_floor_add_one _).le
  simpa using h

theorem reduce (s : Select n) {C e : ℚ} (hc : 0 < C) (hs : Correct s C)
    (he : 0 < e) (E : EdgeList n) [NeZero n] :
    let t := run s (matrix E) (e/C)
    let P := cells t.2
    (t.2.length:ℝ) < ((C:ℝ) / e)^2 ∧ Partition P ∧ P.card ≤ 4^t.2.length ∧
    topCut 1 (embed (matrix E) - embed t.1) ≤ (e:ℝ) * F (embed (matrix E)) ∧
    ∀ S T, |(edges E S T : ℚ) - predict P t.1 S T| < e * (n:ℚ)^2 := by
  let A := matrix E
  let t := run s A (e/C)
  have cp : 0 < (C:ℝ) := by exact_mod_cast hc
  obtain ⟨ht,hi,hp⟩ := run_spec s A (div_pos he hc)
  have hfix : 1 / ((↑(e/C : ℚ):ℝ)^2) = ((C:ℝ) / e)^2 := by
    rw [Rat.cast_div,one_div,← inv_pow,inv_div]
  rw [hfix] at hi
  have hres : topCut 1 (embed A - embed t.1) ≤ (e:ℝ) * F (embed A) := by
    rw [← embed_sub]
    refine (hs _).trans ((mul_le_mul_of_nonneg_left hp cp.le).trans_eq ?_)
    rw [Rat.cast_div,← mul_assoc,mul_div_cancel₀ _ cp.ne']
  exact ⟨hi,cells_partition _,cells_card _,hres,block_estimator E ht he hres⟩
end Reduction
