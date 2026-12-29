import Price
import ProjectSeed
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open Ports SimpleGraph StoredForestHosts
attribute [local instance] Classical.propDecidable
variable {v : Key N → ℝ}

theorem up_exact (h : Layout p G A q) (hp : ∀ e ∈ A, v (p.key e) = (w e:ℝ))
     (hb : IsConnectivityPreserver G A B q) :
    LightSpanners.totalWeight (p.up B) v ≤ (totalWeight w B : ℝ)+LightSpanners.totalWeight p.inner v := by
  let I := p.inner.edgeFinset
  let J := B.image p.key
  have heq : (p.up B).edgeFinset = I ∪ J := by
    ext k
    rw [mem_edgeFinset,up,edgeSet_sup,Set.mem_union,LightSpanners.mem_edgeGraph,mem_union]
    simp only [I,J,mem_edgeFinset]
    exact or_congr Iff.rfl ⟨And.left,fun h' => ⟨h',by
      obtain ⟨e,he,rfl⟩ := mem_image.mp h'
      exact outside h (hb.1 he)⟩⟩
  have hd : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro k hi hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact h.diff e (hb.1 he) (((p.inner).mem_edgeSet.mp (mem_edgeFinset.mp hi)).2)
  have hJ : (∑ k ∈ J, v k) = (totalWeight w B : ℝ) := by
    rw [show J = B.image p.key from rfl,sum_image (h.inj.mono (show (B:Set (Fin m)) ⊆ A from hb.1))]
    simp only [totalWeight,NNReal.coe_sum]
    exact sum_congr rfl (fun e he => hp e (hb.1 he))
  have ht : (∑ k ∈ (p.up B).edgeFinset, v k) ≤ (totalWeight w B:ℝ)+∑ k ∈ I,v k := by
    rw [heq,sum_union hd,hJ,add_comm]
  unfold I at ht
  unfold LightSpanners.totalWeight
  convert ht using 3
  all_goals first | exact Subsingleton.elim _ _ | (congr 3; exact Subsingleton.elim _ _)

theorem down_exact (h : Layout p G A q) (hp : ∀ e ∈ A, v (p.key e) = (w e:ℝ)) {Q : SimpleGraph (Fin N)}
    (hv : ∀ k ∈ (p.up A).edgeSet, 0 < v k) (hq : Q ≤ p.up A) :
    (totalWeight w (p.down A Q.edgeFinset) : ℝ) ≤ LightSpanners.totalWeight Q v := by
  let D := p.down A Q.edgeFinset
  have hs : D ⊆ A := filter_subset _ _
  have hk : D.image p.key ⊆ Q.edgeFinset := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp he).2
  calc
    _ ≤ ∑ k ∈ D.image p.key, v k := by
      rw [sum_image (h.inj.mono (show (D:Set (Fin m)) ⊆ A from hs))]
      simp only [totalWeight,NNReal.coe_sum]
      exact sum_le_sum (fun e he => (hp e (hs he)).symm.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hk
      (fun k hk _ => (hv k (edgeSet_mono hq (mem_edgeFinset.mp hk))).le)

set_option maxHeartbeats 900000 in
theorem sharp_seed :
    ∃ P : Polynomial ℕ, ∀ {n m N q b : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
    {A : Ids m} {w : Fin m → ℝ≥0} {d : Rows n m} {xs : List (Row N)}, Layout p G A q → Represents d G w A b →
    Valid xs → graph xs = p.up A → (∀ e ∈ A, realWeight xs (p.key e) = (w e:ℝ)) →
    LightSpanners.totalWeight p.inner (realWeight xs) ≤ ((N*N:ℕ):ℝ)*tiny N b m → q+2 < N →
    let z := p.prepare A xs q
    Cover G A z.1 q z.2.1 ∧
    IsConnectivityPreserver G A z.1 q ∧
    (totalWeight w z.1 : ℝ) ≤ 2*(minimumPreserverWeight G w A q : ℝ) ∧
    z.2.2 ≤ P.eval (size xs q 1 0 1 0) := by
  obtain ⟨time,P,hc,ht⟩ := assembled_polynomial SeedMatrix.Meter.polynomial_seed
  refine ⟨P,?_⟩
  intro n m N q b p G A w d xs h hd hv hg hp hi hn
  obtain ⟨hz,hpack,_,hw⟩ := hc N xs hv q hn
  let Q := LightSpanners.edgeGraph ((actual N).seed xs q).1.1
  have hEQ : Q.edgeFinset = ((actual N).seed xs q).1.1 := hz.1
  have hs : Q ≤ p.up A := hg ▸ hz.2.1.1
  rw [hg] at hpack
  refine ⟨?_,?_,?_,hw.trans (ht N xs q q 1 0 1 0 hv)⟩
  · have hzCover := covers h hs hpack
    rw [hEQ] at hzCover
    exact hzCover
  · have hQ : IsFTConnectivityPreserver (p.up A) Q q := hg ▸ hz.2.1
    have hP := seed_preserves h hQ
    rw [hEQ] at hP
    exact hP
  · obtain ⟨B,hB,he,_⟩ := minimumPreserverWeight_attained G w A q
    have hu := up_preserves h hB
    rw [← hg] at hu
    have hz' : LightSpanners.totalWeight Q (realWeight xs) ≤
        2*LightSpanners.totalWeight (p.up B) (realWeight xs) := hz.2.2.2 _ hu
    have hdown := down_exact h hp (fun k hk => real_pos hv k (by rw [hg];exact hk)) hs
    rw [hEQ] at hdown
    dsimp only [Ports.prepare]
    rw [← he]
    apply sharpen N hd (filter_subset _ _) hB.1
    exact hdown.trans (hz'.trans (mul_le_mul_of_nonneg_left
      ((up_exact h hp hB).trans (add_le_add le_rfl hi)) (by norm_num)))

end LightEFTSpanners.NativeWeighted.Layers.Exact
