import UniqueShortestPaths.Fibres

/-! Theorem 3.12, forward direction. The endpoint pairing is unique on the
prescribed side. Group the other system by these endpoints and assign cycles
to a fixed index, following p. 21 and footnotes 9–10. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Atom V} {W : Weights V}

theorem owner_exists (i₀ : I) (hwR : Reduced W) (hd : demand W = demand (tally P))
    (q : Atom V) : ∃ i, 0 < W q → Fits (P i) q := by
  by_cases hw : 0 < W q
  · by_cases he : q.val.source = q.val.target
    · by_cases hc : q.val.Circuit
      · exact ⟨i₀,fun _ => .inr hc⟩
      · exact ⟨i₀,fun _ => by
          exfalso
          exact hc (by
            rcases q.property with h|h
            · exact False.elim (long_distinct h (hwR.long q hw) he)
            · exact h)⟩
    let e : Arc V := ⟨(q.val.source,q.val.target),he⟩
    have hp : 0 < demand W e := (total_pos hwR.nn ends_nn e).mpr
      ⟨q,hw,by simp [e,ends_pos he]⟩
    rw [hd] at hp
    obtain ⟨r,hr,hr'⟩ := (total_pos (tally_nn _) ends_nn e).mp hp
    obtain ⟨i,rfl⟩ := tally_pos.mp hr
    exact ⟨i,fun _ => .inl (same_end (p := q.val) (by simp [e,ends_pos he]) hr')⟩
  exact ⟨i₀,fun h => False.elim (hw h)⟩

theorem endpoint_injective (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (hc : Consistent (paths P)) (hi : Function.Injective P)
    {e : Arc V} {i j : I} (h : 0 < (P i).val.ends e) (h' : 0 < (P j).val.ends e) :
    i = j :=
  hi (same_prescription hc (hr.distinct_ends hs i) (same_end h h'))

theorem group_system (i₀ : I) (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (hc : Consistent (paths P)) (hi : Function.Injective P)
    (hw : Reduced W) (hd : demand W = demand (tally P)) :
    ∃ B : I → Weights V, (∀ i, Fibre (P i) (B i)) ∧ ∑ i, B i = W := by
  choose k hk using owner_exists i₀ hw hd
  let B : I → Weights V := fun i q => if k q = i then W q else 0
  have hsum : ∑ i, B i = W := by
    funext q
    simp [Finset.sum_apply,B]
  have hn (i : I) : 0 ≤ B i := by
    intro q
    unfold B
    split
    · exact hw.nn q
    · exact le_rfl
  have hfit (i : I) (q : Atom V) (hq : 0 < B i q) : Fits (P i) q := by
    unfold B at hq
    split at hq
    · subst i; exact hk q hq
    · exact False.elim (lt_irrefl _ hq)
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
  · have h := congrFun hd e
    rw [← hsum,map_sum,demand,total_tally,Finset.sum_apply,Finset.sum_apply] at h
    have hj (j : I) (hj : j ≠ i) : ¬ 0 < (P j).val.ends e :=
      fun hp' => hj (endpoint_injective hr hs hc hi hp' hp)
    rw [sum_eq_single i (fun j _ hji => hzero j e (hj j hji)) (by simp),
        sum_eq_single i (fun j _ hji => le_antisymm (le_of_not_gt (hj j hji))
          (ends_nn _ e)) (by simp)] at h
    exact h
  rw [hzero i e hp]
  exact le_antisymm (ends_nn _ e) (le_of_not_gt hp)

theorem unique_reduced (i₀ : I) (hr : Reduced (tally P)) (hi : Function.Injective P)
    (h : Strong (paths P)) (hw : Reduced W) (he : boundary W = boundary (tally P)) :
    W = tally P := by
  obtain ⟨hs,hc⟩ := strong_regular h
  obtain ⟨hl,hd⟩ := hw.split hr he
  obtain ⟨B,hb,hb'⟩ := group_system i₀ hr hs hc hi hw hd
  have rival : Rival (multiflow (paths P)) (fun i => load (B i)) := by
    refine ⟨fun i => total_nn (hb i).nn Path.nonneg, fun i => (hb i).inc,?_⟩
    rw [← map_sum,hb',hl,load,total_tally]
    rfl
  have heq := strong_implies_rigid h _ rival
  have hpoint (i : I) : B i = point (P i) :=
    (hb i).point_of_load (hs i) (hr.distinct_ends hs i) (congrFun heq i)
  rw [← hb',tally]
  exact sum_congr rfl fun i _ => hpoint i

end UniqueShortestPaths
