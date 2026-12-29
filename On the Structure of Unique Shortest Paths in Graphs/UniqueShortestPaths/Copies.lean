import UniqueShortestPaths.Reduced

/-! Page 23 after Theorem 3.12. Preserve the multiplicity of each prescribed
word. Each rival term is divided equally among all copies of its owner. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Atom V} {W : Weights V}

theorem group_copies (i₀ : I) (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (hc : Consistent (paths P)) (hw : Reduced W) (hd : demand W = demand (tally P)) :
    ∃ B : I → Weights V, (∀ i, Fibre (P i) (B i)) ∧ ∑ i, B i = W := by
  choose k hk using owner_exists i₀ hw hd
  let B : I → Weights V := fun i q =>
    point (P i) (P (k q)) * (W q / tally P (P (k q)))
  have ht (q : Atom V) : 0 < tally P (P (k q)) := tally_pos.mpr ⟨_,rfl⟩
  have hsum : ∑ i, B i = W := by
    funext q
    simp only [Finset.sum_apply,B,← sum_mul]
    rw [show (∑ i, point (P i) (P (k q))) = tally P (P (k q)) by rw [tally,Finset.sum_apply]]
    exact mul_div_cancel₀ _ (ht q).ne'
  have hn (i : I) : 0 ≤ B i :=
    fun q => mul_nonneg (point_nn _ _) (div_nonneg (hw.nn q) (ht q).le)
  have hfit (i : I) (q : Atom V) (hq : 0 < B i q) : Fits (P i) q := by
    by_cases he : P (k q) = P i
    · rw [← he]
      apply hk
      exact lt_of_le_of_ne (hw.nn q) (fun e => by
        have hh : W q = 0 := e.symm
        simp [B,hh] at hq)
    simp [B,point,he] at hq
  have hzero (i : I) (e : Arc V) (hz : ¬ 0 < (P i).val.ends e) : demand (B i) e = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (total_nn (hn i) ends_nn e)
    obtain ⟨q,hq,hq'⟩ := (total_pos (hn i) ends_nn e).mp h
    rcases fits_ends (hfit i q hq) with he|he
    · exact hz (he ▸ hq')
    rw [he] at hq'
    exact lt_irrefl _ hq'
  refine ⟨B,fun i => ⟨hn i,hfit i,?_⟩,hsum⟩
  funext e
  by_cases hp : 0 < (P i).val.ends e
  · have h1 : (P i).val.ends e = 1 := by
      simp only [Path.ends,edge_apply] at hp ⊢
      split <;> simp_all
    have each (j : I) : demand (B j) e = (P j).val.ends e * demand (B i) e := by
      by_cases hj : 0 < (P j).val.ends e
      · have eq := same_prescription hc (hr.distinct_ends hs j) (same_end hj hp)
        have same : B j = B i := by funext q; simp only [B,eq]
        rw [same,eq,h1,one_mul]
      rw [hzero j e hj,le_antisymm (le_of_not_gt hj) (ends_nn _ e),zero_mul]
    have h := congrFun hd e
    rw [← hsum,map_sum,demand,total_tally,Finset.sum_apply,Finset.sum_apply] at h
    have pos : 0 < ∑ j, (P j).val.ends e :=
      sum_pos' (fun j _ => ends_nn _ e) ⟨i,mem_univ _,hp⟩
    rw [h1]
    apply mul_left_cancel₀ pos.ne'
    rw [mul_one,sum_mul]
    exact (sum_congr rfl fun j _ => (each j).symm).trans h
  rw [hzero i e hp]
  exact le_antisymm (ends_nn _ e) (le_of_not_gt hp)

theorem unique_reduced_copies (i₀ : I) (hr : Reduced (tally P))
    (h : Strong (paths P)) (hw : Reduced W) (he : boundary W = boundary (tally P)) :
    W = tally P := by
  obtain ⟨hs,hc⟩ := strong_regular h
  obtain ⟨hl,hd⟩ := hw.split hr he
  obtain ⟨B,hb,hb'⟩ := group_copies i₀ hr hs hc hw hd
  have rival : Rival (multiflow (paths P)) (fun i => load (B i)) := by
    refine ⟨fun i => total_nn (hb i).nn Path.nonneg, fun i => (hb i).inc,?_⟩
    rw [← map_sum,hb',hl,load,total_tally]
    rfl
  have heq := strong_implies_rigid h _ rival
  have hpoint (i : I) : B i = point (P i) :=
    (hb i).point_of_load (hs i) (hr.distinct_ends hs i) (congrFun heq i)
  rw [← hb',tally]
  exact sum_congr rfl fun i _ => hpoint i

theorem multipath_3_12 (P : I → Atom V)
    (hr : Reduced (tally P)) (hk : 2 ≤ Fintype.card I) :
    Strong (paths P) ↔ (∀ i, (paths P i).Simple) ∧ Consistent (paths P) ∧
      ¬ ∃ W, Reduced W ∧ boundary W = boundary (tally P) ∧ W ≠ tally P := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular h
    refine ⟨hs,hc,?_⟩
    rintro ⟨W,hw,he,hn⟩
    exact hn (unique_reduced_copies i hr h hw he)
  · rintro ⟨hs,hc,hn⟩
    apply (theorem_3_5 _ hs hk).mpr
    exact Classical.byContradiction fun h => hn (alternative_reduced hr hs hc h)

end UniqueShortestPaths
