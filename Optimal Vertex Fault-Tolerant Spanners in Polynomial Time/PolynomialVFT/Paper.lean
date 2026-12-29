import PolynomialVFT.Runtime
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f k U : ℕ}

def Dense (G : SimpleGraph V) (f : ℕ) :=
  f ≤ Fintype.card V ∧ f*Fintype.card V ≤ G.edgeFinset.card

/-- Early return, including f > n and the empty graph. -/
theorem sparse_case (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hk : 1 ≤ k) (hd : ¬ Dense G f) : Result G G w k f 1 := by
  have ht : 1 ≤ 2*k-1 := by omega
  have hg : IsVFTSpanner G G w (2*k-1) f :=
    covered_edges_spanner le_rfl (fun _ he => covered_of_mem ht hw he)
  refine ⟨⟨le_rfl,hg.distance_le ht⟩,?_⟩
  rw [one_pow,one_mul]
  by_cases h : f ≤ Fintype.card V
  · have hm := lt_of_not_ge fun hm => hd ⟨h,hm⟩
    exact (Nat.pow_le_pow_left hm.le k).trans (scale h hk)
  · apply le_trans (Nat.pow_le_pow_left (edges G) _)
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_ge h) (k-1)))
    rw [← pow_mul,← pow_add,show 2*k = k-1+(k+1) by omega]

/-- Finite integer form of the simultaneous guarantees of Theorem 1.1.
The dense branch counts the exact fast algorithm in the normalized model. -/
theorem randomized (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    let _ : NeZero f := ⟨by omega⟩
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      Result G (fastOutput G w k x) w k f sizeC) ∧
    ∀ U : ℕ, f^(k-1)*Fintype.card V^(k+1) ≤ U^k →
      ∑ x : Batch V f (rounds V f), randomizedWork G w k x ≤
        Fintype.card (Batch V f (rounds V f)) * (3*(16*98304*logs V*sizeC*
          target (Fintype.card V) G.edgeFinset.card k f U))) := by
  intro
  by_cases hd : Dense G f
  · exact .inr ⟨hd, fast_whp G w hw hk hd.1, fun _ hu => lemma45 G w hw hk hd.1 hd.2 hu⟩
  · exact .inl ⟨hd,sparse_case G w hw hk hd⟩

/-- Normalized dense shortest-path charges (quadratic per sampled graph).
All input edges are tested once, including skips. -/
def basicWork (G : SimpleGraph V) (w : Sym2 V → ℝ) :=
  (greedyInput G w).length * (16*(depth V*3)) *
    (Fintype.card V^2 + G.edgeFinset.card + Fintype.card V + 1)

omit [DecidableEq V] in
theorem lemma34 (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    basicWork G w ≤ 192 * depth V * G.edgeFinset.card * (Fintype.card V + 1)^2 := by
  unfold basicWork
  rw [(greedyInput_perm G _).length_eq,length_toList]
  apply le_trans (Nat.mul_le_mul_left _ (show Fintype.card V^2 + G.edgeFinset.card +
    Fintype.card V + 1 ≤ 4*(Fintype.card V+1)^2 by nlinarith [edges G]))
  exact le_of_eq (by ring)

theorem simple_randomized (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    let _ : NeZero f := ⟨by omega⟩
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ WHP (Fintype.card V) (fun r : Tape V f (depth V*3) =>
       Result G (output G w (basic w (2*k-1) r)) w k f (2*64*64^2)) ∧
      basicWork G w ≤ 192*depth V*G.edgeFinset.card*(Fintype.card V+1)^2) := by
  intro
  by_cases hd : Dense G f
  · exact .inr ⟨hd,theorem13 G w hw k hk hd.1,lemma34 G w⟩
  · exact .inl ⟨hd,sparse_case G w hw hk hd⟩

def package (G : SimpleGraph V) (w : Sym2 V → ℝ) (k f D B : ℕ)
    {I R : Type} [Fintype I] [Fintype R] (h : I → V → R) :=
  Fintype.card I ≤ B ∧ Final G w k f D h ∧
  ∀ U : ℕ, f^(k-1)*Fintype.card V^(k+1) ≤ U^k →
    let H := output G w (fast (bucketSets h) (2*k-1) (10*(2+2*D)))
    f*work G H k ((200*D+40)*Fintype.card I*f*Fintype.card V) (bucketSets h) ≤
      16*((200*D+40)*B)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)*
        target (Fintype.card V) G.edgeFinset.card k f U

theorem package_of {G : SimpleGraph V} {w : Sym2 V → ℝ} {D B : ℕ}
    {I R : Type} [Fintype I] [Fintype R] {h : I → V → R} (hd : Dense G f)
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hs : Fintype.card I ≤ B) (ho : Final G w k f D h) :
    package G w k f D B h := by
  refine ⟨hs,ho,fun U hu => ?_⟩
  apply le_trans (lemma56 G w ho hk hf hd.1 hd.2 hu)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)))

/-- Theorem 1.2. The first family uses an alternative balanced construction.
The second uses the paper's polynomial map, with prime field rounding. -/
theorem deterministic_paper (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    let _ : NeZero (16*f) := ⟨by omega⟩
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧
      (∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
       ∃ code : Groups V (16*f) ↪ (Fin (depth V) → ZMod p),
         package G w k f 4 ((32*f*depth V)^3) (compressed code)) ∧
      (∀ D : ℕ, 1 ≤ D → Fintype.card V ≤ f^D →
       ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
       ∃ code : Groups V p ↪ (Fin D → ZMod p),
         package G w k f (2*D) (8*D*f) (small code))) := by
  intro
  by_cases hd : Dense G f
  · refine .inr ⟨hd,?_,?_⟩
    · obtain ⟨p,hp,c,hs,ho⟩ := general G w hw k f hk hf hd.1
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨p,hp,c,package_of hd hk hf hs ho⟩
    · intro D hD hpoly
      obtain ⟨p,hp,c,_,hs,ho⟩ := improved G w hw k f D hk hf hd.1 hD hpoly
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨p,hp,c,package_of hd hk hf (by rw [ZMod.card]; exact hs) ho⟩
  · exact .inl ⟨hd,sparse_case G w hw hk hd⟩
end PolynomialVFT
