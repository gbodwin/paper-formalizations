import Notes.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Both matrix suprema are maxima, independently of the greedy proof. -/
noncomputable section
namespace FiniteMax
open Notes Finset
open scoped Classical Matrix.Norms.Frobenius
variable {V W : Type*} [Fintype V] [Fintype W]

theorem norm_frob (A : Mat V W) : ‖A‖ = F A := by
  rw [Matrix.frobenius_norm_def]
  change _ = √(∑ i, ∑ j, A i j * A i j)
  simp [Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,← sq]

def generator (p : Finset V × Finset W) := box p.1 p.2

omit [Fintype V] [Fintype W] in
theorem cut_iff (A : Mat V W) (k : ℕ) : Cut k A ↔
    ∃ s : Finset (Finset V × Finset W), s.card ≤ k ∧
      A ∈ Submodule.span ℝ (generator '' (s : Set (Finset V × Finset W))) := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨∅,by simp,Submodule.zero_mem _⟩
    | @one M hM r =>
      obtain ⟨U,D,rfl⟩ := hM
      exact ⟨{(U,D)},by simp,Submodule.smul_mem _ r (Submodule.subset_span
        ⟨(U,D),by simp,rfl⟩)⟩
    | add _ _ ih jh =>
      obtain ⟨s,hs,ha⟩ := ih
      obtain ⟨t,ht,hb⟩ := jh
      refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),Submodule.add_mem _ ?_ ?_⟩
      · exact Submodule.span_mono (Set.image_mono (by simp)) ha
      · exact Submodule.span_mono (Set.image_mono (by simp)) hb
    | mono h _ ih =>
      obtain ⟨s,hs,ha⟩ := ih
      exact ⟨s,hs.trans h,ha⟩
  · rintro ⟨s,hs,ha⟩
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp ha
    have hc := cost_sum (boxes V W) univ (fun i : s => c i • generator i.val)
      (fun i _ => cut_one _ _ _)
    exact .mono (by simpa using hs) hc

theorem cut_closed (k : ℕ) : IsClosed {A : Mat V W | Cut k A} := by
  let J := {s : Finset (Finset V × Finset W) // s.card ≤ k}
  let L (s : J) := Submodule.span ℝ (generator '' (s.val : Set (Finset V × Finset W)))
  have eq : {A : Mat V W | Cut k A} = ⋃ s : J, (L s : Set (Mat V W)) := by
    ext A
    rw [Set.mem_ofPred_eq,cut_iff,Set.mem_iUnion]
    exact ⟨fun ⟨s,h,hs⟩ => ⟨⟨s,h⟩,hs⟩,fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun s => (L s).closed_of_finiteDimensional

theorem rank_closed (k : ℕ) : IsClosed {A : Mat V W | A.rank ≤ k} := by
  let T : Mat V W ≃ₗ[ℝ] ((W → ℝ) →L[ℝ] (V → ℝ)) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  have ho := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := W → ℝ) (F := V → ℝ) (k+1)).preimage
    T.toLinearMap.continuous_of_finiteDimensional
  convert ho.isClosed_compl using 1
  ext A
  change A.rank ≤ k ↔ ¬ ↑(k+1 : ℕ) ≤ A.mulVecLin.rank
  rw [LinearMap.rank, ← Module.finrank_eq_rank]
  rw [Nat.cast_le,not_le]
  exact Nat.lt_succ_iff.symm

theorem attained (b : Budget (Mat V W)) (k : ℕ) (R : Mat V W)
    (h : IsClosed {A | b.fits k A}) :
    IsGreatest ((frob V W).values b k R) ((frob V W).restricted b k R) := by
  let g := frob V W
  let S := {A | b.fits k A} ∩ {A | g.dot R A = g.dot A A}
  have hc (i : V) (j : W) : Continuous (fun M : Mat V W => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hs : IsClosed S := by
    refine h.inter (isClosed_eq ?_ ?_)
    · change Continuous (fun A : Mat V W => ∑ i, ∑ j, R i j * A i j)
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hc i j)
    · change Continuous (fun A : Mat V W => ∑ i, ∑ j, A i j * A i j)
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hc i j).mul (hc i j)
  have hb : S ⊆ Metric.closedBall 0 (F R) := by
    intro A ha
    rw [Metric.mem_closedBall,dist_zero_right,norm_frob]
    exact Real.sqrt_le_sqrt (by
      change g.dot A A ≤ g.dot R R
      linarith [g.pyth ha.2,g.nn (R-A)])
  have hu : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hs hb
  have hn : S.Nonempty := ⟨0,b.zero _,by rw [Set.mem_ofPred_eq,g.comm,g.zero_left,g.zero_left]⟩
  obtain ⟨B,hB,hm⟩ := hu.exists_isMaxOn hn continuous_norm.continuousOn
  have hg : IsGreatest (g.values b k R) (F B) := by
    refine ⟨⟨B,hB.1,hB.2,rfl⟩,?_⟩
    rintro _ ⟨A,ha,he,rfl⟩
    simpa only [norm_frob] using (show ‖A‖ ≤ ‖B‖ from hm ⟨ha,he⟩)
  change IsGreatest (g.values b k R) (sSup (g.values b k R))
  rw [hg.csSup_eq]
  exact hg

theorem cut_max (k : ℕ) (R : Mat V W) :
    IsGreatest ((frob V W).values (atomic (boxes V W)) k R) (topCut k R) :=
  attained _ _ _ (cut_closed _)

theorem rank_max (k : ℕ) (R : Mat V W) :
    IsGreatest ((frob V W).values (linear V W) k R) (topRank k R) :=
  attained _ _ _ (rank_closed _)
end FiniteMax
