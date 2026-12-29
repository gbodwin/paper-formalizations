import PortLift
import RealRecords
namespace LightEFTSpanners.NativeWeighted.Layers.Ports
open Finset Raw SimpleGraph
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {n m N q : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A B : Ids m}
variable {w : Fin m → ℝ≥0} {v : Key N → ℝ}

structure Prices (p : Ports n m N) (A : Ids m) (w : Fin m → ℝ≥0) (v : Key N → ℝ) : Prop where
  pos : ∀ k ∈ (p.up A).edgeSet, 0 < v k
  link : ∀ e ∈ A, (w e:ℝ) ≤ v (p.key e) ∧ v (p.key e) ≤ 2*(w e:ℝ)
  cheap : ∀ e ∈ A, LightSpanners.totalWeight p.inner v ≤ (w e:ℝ)

theorem inner_le (h : Layout p G A q) (hp : Prices p A w v)
    (ha : A.Nonempty) (hb : IsConnectivityPreserver G A B q) :
    LightSpanners.totalWeight p.inner v ≤ (totalWeight w B : ℝ) := by
  obtain ⟨e,he⟩ := ha
  have l := h.link e he
  obtain ⟨r⟩ := hb.2 ∅ (by simp) ⟨_,l.left_mem⟩ ⟨_,l.right_mem⟩
    ⟨.cons e l he (by simp) (.nil _)⟩
  have hn : B.Nonempty := by
    have general {u z : G.vertexSet} (s : Walk G B ∅ u z) (hne : u.val ≠ z.val) :
        B.Nonempty := by
      cases s with
      | nil => contradiction
      | cons d _ hd _ _ => exact ⟨d,hd⟩
    exact general r (h.diff e he)
  obtain ⟨d,hd⟩ := hn
  exact (hp.cheap d (hb.1 hd)).trans (by
    exact_mod_cast (show w d ≤ totalWeight w B from single_le_sum (f:=w) (fun _ _ => zero_le) hd))

theorem up_bound (h : Layout p G A q) (hp : Prices p A w v)
    (ha : A.Nonempty) (hb : IsConnectivityPreserver G A B q) :
    LightSpanners.totalWeight (p.up B) v ≤ 3*(totalWeight w B : ℝ) := by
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
  have hI := inner_le h hp ha hb
  have hJ : (∑ k ∈ J, v k) ≤ 2*(totalWeight w B : ℝ) := by
    rw [show J = B.image p.key from rfl,sum_image (h.inj.mono (show (B:Set (Fin m)) ⊆ A from hb.1))]
    simp only [totalWeight,NNReal.coe_sum,mul_sum]
    exact sum_le_sum (fun e he => (hp.link e (hb.1 he)).2)
  unfold LightSpanners.totalWeight at *
  rw [heq,sum_union hd]
  unfold I
  have hr : (totalWeight w B:ℝ)+2*(totalWeight w B:ℝ) = 3*(totalWeight w B:ℝ) := by ring
  have hi : (∑ e ∈ p.inner.edgeFinset, v e) ≤ (totalWeight w B:ℝ) := by
    convert hI using 2
    all_goals first | exact Subsingleton.elim _ _ | (congr 2; exact Subsingleton.elim _ _)
  exact (add_le_add hi hJ).trans_eq hr

theorem down_bound (h : Layout p G A q) (hp : Prices p A w v) {Q : SimpleGraph (Fin N)}
    (hq : Q ≤ p.up A) :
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
      exact sum_le_sum (fun e he => (hp.link e (hs he)).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hk
      (fun k hk _ => (hp.pos k (edgeSet_mono hq (mem_edgeFinset.mp hk))).le)

end LightEFTSpanners.NativeWeighted.Layers.Ports
