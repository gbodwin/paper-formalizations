import Notes.Discrepancy
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! A second reading of the rank statements using actual singular values.
This file does not assume an identification of the two definitions. -/
noncomputable section
namespace Spectral
open Notes Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

def tens (u : EuclideanSpace ℝ V) (v : EuclideanSpace ℝ W) : Mat V W :=
  Matrix.vecMulVec u.ofLp v.ofLp

theorem dot_tens (u : EuclideanSpace ℝ V) (v : EuclideanSpace ℝ W) (R : Mat V W) :
    (frob V W).dot (tens u v) R = inner ℝ u (R.toEuclideanLin v) := by
  rw [PiLp.inner_apply]
  change (∑ i, ∑ j, u i * v j * R i j) = ∑ i, inner ℝ (u i) (∑ j, R i j * v j)
  refine sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem pair (u u' : EuclideanSpace ℝ V) (v v' : EuclideanSpace ℝ W) :
    (frob V W).dot (tens u v) (tens u' v') = inner ℝ u u' * inner ℝ v v' := by
  rw [PiLp.inner_apply,PiLp.inner_apply, sum_mul]
  change (∑ i, ∑ j, u i * v j * (u' i * v' j)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,Real.inner_apply]
  ring

theorem rank_sum {ι : Type*} (s : Finset ι) (f : ι → Mat V W) (hf : ∀ i, (f i).rank ≤ 1) :
    (∑ i ∈ s, f i).rank ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_comm s.card]
    exact (linear V W).add (i := 1) (j := s.card) (hf i) ih

def top (k : ℕ) (R : Mat V W) :=
  √(∑ i ∈ range k, R.toEuclideanLin.singularValues i ^ 2)

theorem sum_rect {ι : Type*} (s : Finset ι) (f : ι → Mat V W) (R : Mat V W) :
    (frob V W).dot (∑ i ∈ s, f i) R = ∑ i ∈ s, (frob V W).dot (f i) R := by
  induction s using Finset.induction_on with
  | empty => simp [Geometry.zero_left]
  | @insert i s h ih => rw [sum_insert h,sum_insert h,Geometry.add,ih]

theorem spectral_test (k : ℕ) (R : Mat V W) : top k R ≤ topRank k R := by
  let T := R.toEuclideanLin
  let d := Fintype.card W
  let m := min k d
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  let j : Fin m → Fin d := Fin.castLE (min_le_right _ _)
  let v (i : Fin m) := b (j i)
  let q (i : Fin m) := tens (T (v i)) (v i)
  let Q := ∑ i, q i
  have hr : Q.rank ≤ k := by
    apply le_trans (rank_sum univ q (fun i => Matrix.rank_vecMulVec_le _ _))
    rw [card_univ,Fintype.card_fin]
    exact min_le_left _ _
  have he (i : Fin m) : inner ℝ (T (v i)) (T (v i)) = T.singularValues i.val ^ 2 := by
    rw [← LinearMap.adjoint_inner_right]
    change inner ℝ (b (j i)) ((T.adjoint.comp T) (b (j i))) = T.singularValues (j i).val ^ 2
    rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace (j i),
      T.sq_singularValues_fin finrank_euclideanSpace (j i),real_inner_smul_right,
      b.inner_eq_ite]
    simp
  have eq (i : Fin m) : (frob V W).dot (q i) Q = T.singularValues i.val ^ 2 := by
    rw [Geometry.comm,show Q = ∑ i, q i from rfl, sum_rect, sum_eq_single_of_mem i (mem_univ _)]
    · unfold q
      rw [pair,he]
      change _ * inner ℝ (b (j i)) (b (j i)) = _
      simp
    intro l _ hn
    have hj : j l ≠ j i := fun h => hn (Fin.ext (congrArg (@Fin.val d) h))
    unfold q
    rw [pair]
    change _ * inner ℝ (b (j l)) (b (j i)) = _
    rw [b.inner_eq_ite,ite_eq_right hj,mul_zero]
  have hp : (frob V W).dot R Q = (frob V W).dot Q Q := by
    rw [Geometry.comm,show Q = ∑ i, q i from rfl,sum_rect,sum_rect]
    refine sum_congr rfl fun i _ => ?_
    exact (dot_tens _ _ _).trans ((he i).trans (eq i).symm)
  have hmass : F Q = top k R := by
    change √((frob V W).dot Q Q) = _
    unfold top
    congr 1
    change (frob V W).dot (∑ i, q i) Q = ∑ i ∈ range k, T.singularValues i ^ 2
    rw [sum_rect, sum_congr rfl (fun i _ => eq i), Fin.sum_univ_eq_sum_range
      (fun i => T.singularValues i ^ 2)]
    apply sum_subset (range_mono (min_le_left k d))
    intro i hi hne
    have hd : d ≤ i := by
      simp only [mem_range,not_lt] at hi hne
      omega
    rw [T.singularValues_of_finrank_le (finrank_euclideanSpace.trans_le hd),zero_pow (by decide : 2 ≠ 0)]
  exact le_csSup ((frob V W).bounded (linear V W) k R) ⟨Q,hr,hp,hmass⟩

theorem theorem2 (A : Mat V W) {e : ℝ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    ∃ B : Mat V W, (B.rank : ℝ) < k / e^2 ∧ top k (A-B) ≤ e * F A := by
  obtain ⟨B,hr,h⟩ := Notes.theorem2 A he hk
  exact ⟨B,hr,(spectral_test _ _).trans h⟩

theorem theorem1 (A : Mat V W) {e : ℝ} (he : 0 < e) :
    ∃ B : Mat V W, (B.rank : ℝ) < 1 / e^2 ∧
      (A-B).toEuclideanLin.singularValues 0 ≤ e * F A := by
  obtain ⟨B,hr,h⟩ := theorem2 A he Nat.zero_lt_one
  exact ⟨B,by simpa using hr, by simpa [top, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)] using h⟩

theorem theorem3 (A : Mat V W) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ k ≤ steps f (rounds e), ∃ B : Mat V W, B.rank ≤ k ∧ top (f k) (A-B) ≤ e * F A := by
  obtain ⟨k,hk,B,hr,h⟩ := Notes.theorem3 A he f
  exact ⟨k,hk,B,hr,(spectral_test _ _).trans h⟩

end Spectral
