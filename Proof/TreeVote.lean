import Forests
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

attribute [local instance] Classical.propDecidable
variable {U : Ids m} {t : ℝ≥0} {u v a : G.vertexSet}
noncomputable def tree (G : Graph (Fin n) (Fin m)) (B : Ids m) (a : G.vertexSet) :=
  B.filter fun e => ∃ x y : G.vertexSet, G.IsLink e x.val y.val ∧ NativeReach G B a x

theorem subtree (hf : NativeForest G B) (a : G.vertexSet) :
    NativeForest G (tree G B a) := by
  intro e he u v hl hr
  exact hf e (mem_filter.mp he).1 u v hl (hr.mono (erase_subset_erase e (filter_subset _ _)))

theorem localize (hc : Cover G A H q T) (i : Fin (q+1)) (hu : U ⊆ A \ H)
    (r : Walk G (T i ∪ U) ∅ u v) (ha : NativeReach G (T i) a u) (w : Fin m → ℝ≥0) :
    ∃ r' : Walk G (tree G (T i) a ∪ U) ∅ u v, r'.weight w = r.weight w := by
  induction r with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons x y z e hl he hn r ih =>
    have hstep : e ∈ tree G (T i) a ∪ U ∧ NativeReach G (T i) x y := by
      rcases mem_union.mp he with h|h
      · exact ⟨mem_union_left _ (mem_filter.mpr ⟨h,x,y,hl,ha⟩),.single hl h⟩
      · obtain ⟨hm,hh⟩ := mem_sdiff.mp (hu h)
        exact ⟨mem_union_right _ h,hc.paths i e hm hh x y hl⟩
    obtain ⟨s,hs⟩ := ih (ha.trans hstep.2)
    exact ⟨.cons e hl hstep.1 hn s,by simp only [Walk.weight,hs]⟩

theorem tree_spans (hc : Cover G A H q T) (i : Fin (q+1)) (h : NativeReach G (T i) a v) :
    NativeReach G (tree G (T i) a) a v := by
  obtain ⟨s⟩ := h
  have hp := localize hc i (empty_subset _) (s.mono (subset_union_left)) (.refl a) (fun _ => 0)
  rw [union_empty] at hp
  exact ⟨hp.choose⟩

theorem same_test (hc : Cover G A H q T) (i : Fin (q+1)) (hu : U ⊆ A \ H)
    {e : Fin m} (he : e ∈ A \ H) (hl : G.IsLink e a.val v.val) :
    NativeCovered G w t 0 (T i ∪ U) e ↔ NativeCovered G w t 0 (tree G (T i) a ∪ U) e := by
  constructor
  · intro h F _ hf x y l
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)]
    obtain ⟨r,hr⟩ := h ∅ (empty_subset _) (by simp) x y l
    have hx : NativeReach G (T i) a x := by
      rcases hl.eq_and_eq_or_eq_and_eq l with ⟨h',_⟩|⟨_,h'⟩
      · rw [show x = a from Subtype.ext h'.symm];exact .refl _
      · rw [show x = v from Subtype.ext h'.symm]
        exact hc.paths i e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2 a v hl
    obtain ⟨s,hs⟩ := localize hc i hu r hx w
    exact ⟨s,hs.trans_le hr⟩
  · intro h F hs hf x y l
    have hsub : tree G (T i) a ∪ U ⊆ T i ∪ U := union_subset_union (filter_subset _ _) Subset.rfl
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)]
    obtain ⟨r,hr⟩ := h ∅ (empty_subset _) (by simp) x y l
    exact ⟨r.mono hsub,by simpa using hr⟩

end LightEFTSpanners.NativeWeighted.Layers.Exact
