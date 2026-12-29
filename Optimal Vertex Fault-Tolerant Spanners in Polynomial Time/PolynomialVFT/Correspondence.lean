import PolynomialVFT.Paper
import PolynomialVFT.Accuracy
import VFTSpanners.ShortestPaths
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V]

theorem miss_iff (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (t : ℕ)
    (E : Labels V) (u v : V) (S : Finset V) :
    miss w t E s(u,v) S ↔ ENNReal.ofReal ((t : ℝ)*w s(u,v)) <
      faultDistance (edgeGraph E) w (univ \ S) u v := by
  rw [← not_le, distance_le_iff_exists_walk _ w hw _ _ _ _
    (mul_nonneg (Nat.cast_nonneg _) (hw _))]
  apply not_congr
  constructor
  · rintro ⟨a,b,he,p,hp,hl⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨p,by simpa [Avoids,Inside] using hp,hl⟩
    · exact ⟨p.reverse,by simpa [Avoids,Inside] using hp,by simpa [walkWeight] using hl⟩
  · rintro ⟨p,hp,hl⟩
    exact ⟨u,v,rfl,p,by simpa [Avoids,Inside] using hp,hl⟩

omit [Fintype V] [DecidableEq V] in
theorem layer_symm {G : SimpleGraph V} {S : Finset V} {u v : V} {t : ℕ}
    (h : Layer G S t u v) : Layer G S t v u := by
  obtain ⟨p,hp,hl⟩ := layers.mp h
  exact layers.mpr ⟨p.reverse,by simpa [Inside] using hp,by simpa using hl⟩

omit [Fintype V] in
theorem no_iff {I : Type} [Fintype I] (S : I → Finset V) (t : ℕ) (E : Labels V) (u v : V) :
    no S t E s(u,v) = count (fun i =>
      u ∈ S i ∧ v ∈ S i ∧ ¬Layer (edgeGraph E) (S i) t u v) := by
  apply count_congr
  intro i
  simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨⟨hu,hv⟩,hn⟩
    exact ⟨hu,hv,fun h => hn ⟨u,v,rfl,h⟩⟩
  · rintro ⟨hu,hv,hn⟩
    refine ⟨⟨hu,hv⟩,?_⟩
    rintro ⟨a,b,he,h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn h
    · exact hn (layer_symm h)

/-- Lemma 5.3 for ordered pairs, spelling out numerical constants and
retaining both orientations. Empty diagonal slots contain no edges. -/
theorem lemma53 {I R : Type} [Fintype I] [Fintype R] {h : I → V → R}
    {D f : ℕ} (hf : 1 ≤ f) (hn : f ≤ Fintype.card V)
    (hb : Balanced h f) (hc : Sparse h f) (hr : Fintype.card R ≤ 4*D*f)
    (u v : V) (huv : u ≠ v) (F : Finset V) (hF : F.card ≤ f) (hd : Disjoint F s(u,v).toFinset) :
    (∀ i, f*(bucketSets h i).card ≤ 20*Fintype.card V) ∧
    hits (bucketSets h) s(u,v) ≤ (2+2*D)*Fintype.card I ∧
    Fintype.card I ≤ 10*clean (bucketSets h) s(u,v) F := by
  rw [← uncap hb]
  exact ⟨(design_hash hf hn hc hr).small,hits_upper hc hr u v huv,clean_lower hf hn hc u v huv F hF hd⟩

end PolynomialVFT
