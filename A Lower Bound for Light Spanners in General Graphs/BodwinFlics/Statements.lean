import BodwinFlics.Rigidity
import VFTSpanners.Moore

/-! Statements in arXiv:2406.04459v3. Fixed integer exponents are
cleared by taking positive powers throughout. Constants and size cutoffs
precede every graph-size quantifier. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners

/-- γ(n,2k) from §3, maximum over all simple graphs, including disconnected graphs. -/
noncomputable def gamma (n k : ℕ) : ℝ := extremalEdges n (2*k)

theorem gamma_nonneg (n k : ℕ) : 0 ≤ gamma n k := Nat.cast_nonneg _

/-- Conjecture 2 in its §3 extremal formulation. The reciprocal constant
has already been raised to the kth power. -/
def GC (k : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n:ℝ)^(k+1) ≤ A * gamma n k ^ k

/-- A concrete n-vertex graph and an actual minimum spanning tree.
Weights off the edge set are arbitrary positive extensions. -/
structure Input (n : ℕ) where
  G : SimpleGraph (Fin n)
  w : Sym2 (Fin n) → ℝ
  positive : ∀ e, 0 < w e
  T : SimpleGraph (Fin n)
  mst : IsMinimumSpanningTree G T w

namespace Input
variable {n : ℕ}
theorem nonneg (X : Input n) (e) : 0 ≤ X.w e := (X.positive e).le

noncomputable def ratio (X : Input n) (H : SimpleGraph (Fin n)) : ℝ :=
  lightness H X.T X.w

theorem ratio_nonneg (X : Input n) (H : SimpleGraph (Fin n)) : 0 ≤ X.ratio H := by
  unfold ratio lightness totalWeight
  exact div_nonneg (Finset.sum_nonneg fun e _ => X.nonneg e)
    (Finset.sum_nonneg fun e _ => X.nonneg e)

theorem ratio_eq (X : Input n) (H T : SimpleGraph (Fin n))
    (hm : IsMinimumSpanningTree X.G T X.w) : X.ratio H = lightness H T X.w := by
  unfold ratio lightness
  rw [X.mst.weight_eq hm]

end Input

def stretch (k : ℕ) (ε : ℝ) : ℝ := (1+ε)*(2*(k:ℝ)-1)

/-- ε = Θ_k(n^(-1/(2k−1))). -/
def Scale (k n : ℕ) (A ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1/2 ∧ 1 ≤ A * (ε^(2*k-1) * n) ∧ ε^(2*k-1) * n ≤ A

/-- Theorem 4 conclusion with a uniform family at all sufficiently large
orders, as needed for Corollary 5. -/
def LowerFamily (k : ℕ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ε : ℝ) (X : Input n), Scale k n A ε ∧
      ∀ H, IsSpanner X.G H X.w (stretch k ε) → (n:ℝ) ≤ B * ε * X.ratio H ^ k

/-- Target of the construction, before applying the rigidity direction of Theorem 6. -/
def GirthFamily (k : ℕ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ε : ℝ) (X : Input n), Scale k n A ε ∧
      WeightedGirthAbove X.G X.w ((1+ε)*(2*(k:ℝ))) ∧
      (n:ℝ) ≤ B * ε * X.ratio X.G ^ k

/-- Corollary 5. 1/k + 1/(k(2k−1)) is exactly 2/(2k−1). -/
def FixedStretch (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ X : Input n, ∀ H, IsSpanner X.G H X.w (2*(k:ℝ)-1) →
      (n:ℝ)^2 ≤ C * X.ratio H ^ (2*k-1)

/-- §1.1, first reduction. -/
theorem lower_of_girth {k : ℕ} (hg : GirthFamily k) : LowerFamily k := by
  obtain ⟨A,B,hA,hB,n₀,h⟩ := hg
  refine ⟨A,B,hA,hB,n₀, fun n hn => ?_⟩
  obtain ⟨ε,X,hε,hg,hw⟩ := h n hn
  refine ⟨ε,X,hε,fun H hs => ?_⟩
  rw [construction_rigid k hε.1.le X.nonneg hg hs]
  exact hw

attribute [local instance] Classical.propDecidable

/-- Theorem 1 with the finite constant from the Moore bound. -/
theorem theorem1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e) (k : ℕ) (hk : 1 ≤ k) :
    ∃ H, IsSpanner G H w (2*(k:ℝ)-1) ∧
      H.edgeFinset.card ^ k ≤
        2^k * (Fintype.card V)^(k+1) := by
  classical
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨H,hs,hg⟩ := theorem6_exists G (fun e => (hw e).le)
    (by linarith : 1 ≤ 2*(k:ℝ)-1)
  refine ⟨H,hs,moore_edge_bound H k hk ?_⟩
  intro a p hp
  have h := length_gt_of_weightedGirth (fun e _ => hw e) hg p hp
  rw [sub_add_cancel] at h
  exact_mod_cast h

/-- k=1 is unconditional. Complete graphs have girth strictly above two. -/
theorem gc_one : GC 1 := by
  classical
  refine ⟨4, by norm_num, 2, fun n hn => ?_⟩
  have h := edge_count_le_extremal (⊤ : SimpleGraph (Fin n)) n (2*1)
    (by simp) (fun _ _ hp => hp.three_le_length)
  have hm : n.choose 2 ≤ extremalEdges n (2*1) := by
    apply le_trans _ h
    have hc := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    rw [Fintype.card_fin] at hc
    apply le_of_eq
    convert hc.symm using 2
    ext e
    simp
  rw [Nat.choose_two_right] at hm
  have hpar : n * (n-1) = 2 * (n * (n-1) / 2) := by
    have hchoose := Nat.add_one_mul_choose_eq (n-1) 1
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.choose_one_right, Nat.choose_two_right] at hchoose
    simpa [mul_comm] using hchoose
  have hn' : n^2 ≤ 4 * extremalEdges n (2*1) := by
    nlinarith [Nat.mul_le_mul_left n (show n ≤ 2*(n-1) by omega)]
  simp only [gamma, pow_one]
  exact_mod_cast hn'

end BodwinFlics
