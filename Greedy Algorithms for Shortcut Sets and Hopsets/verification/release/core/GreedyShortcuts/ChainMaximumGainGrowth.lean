import GreedyShortcuts.ChainBatchComposition

/-! A single step can recharge a different candidate, but its new
gain is bounded by two old candidate gains. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem distance_eq_of_internal_candidate (H : Finset (V × V)) {e : V × V}
    (he : e ∈ candidates T.G) (hn : ¬ T.replacementHead e) :
    ∀ s t, T.distance (insert e H) s t = T.distance H s t := by
  classical
  obtain ⟨u,v⟩ := e
  obtain ⟨hv,hlabel⟩ := not_or.mp hn
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hv
  exact T.distance_insert_internal_eq H ((mem_candidates T.G _).mp he).2
    ((of_not_not hlabel).trans hc) hc

theorem potential_eq_of_internal_candidate (H : Finset (V × V)) {e : V × V}
    (he : e ∈ candidates T.G) (hn : ¬ T.replacementHead e) :
    T.potential (insert e H) = T.potential H :=
  Finset.sum_congr rfl (fun st _ => T.distance_eq_of_internal_candidate H he hn st.1 st.2)

private noncomputable def twoEdgeComposition (e f : V × V) : V × V := by
  classical
  exact if T.edgePrecedes e f then (e.1,f.2)
    else if T.edgePrecedes f e then (f.1,e.2) else e

private theorem twoEdgeComposition_legal {e f : V × V}
    (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G) :
    T.twoEdgeComposition e f ∈ candidates T.G := by
  classical
  unfold twoEdgeComposition
  split
  · rename_i h
    exact T.composed_candidate_legal he hf (Or.inr h)
  · split
    · rename_i h
      exact T.composed_candidate_legal hf he (Or.inr h)
    · exact he

private theorem possible_composite_of_pair {e f a b : V × V}
    (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (ha : a ∈ ({e,f} : Finset (V × V))) (hb : b ∈ ({e,f} : Finset (V × V)))
    (hab : a = b ∨ T.edgePrecedes a b) :
    (a.1,b.2) = e ∨ (a.1,b.2) = f ∨ (a.1,b.2) = T.twoEdgeComposition e f := by
  classical
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · rcases hab with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by simp only [twoEdgeComposition,ite_eq_left h]))
  · rcases hab with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by simp only [twoEdgeComposition,ite_eq_right
        (T.edgePrecedes_asymm hf he h),ite_eq_left h]))
  · exact Or.inr (Or.inl rfl)

/-- A single old composed chord suffices for every coordinate where the
two edges cooperate. The chord is chosen before the source and target. -/
theorem two_insertions_distance_lower_bound {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {e f : V × V} (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G) :
    ∃ g ∈ candidates T.G, ∀ s t, Reachable T.G s t →
      min (T.distance (insert e H) s t)
        (min (T.distance (insert f H) s t) (T.distance (insert g H) s t)) ≤
      T.distance (insert e (insert f H)) s t := by
  classical
  by_cases hehead : T.replacementHead e
  · by_cases hfhead : T.replacementHead f
    · let Q : Finset (V × V) := {e,f}
      have hQ : Q ⊆ candidates T.G := Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)
      have hgood : ∀ a ∈ Q, T.replacementHead a := by
        intro a ha
        simp only [Q,Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hehead
        · exact hfhead
      have hstate : H∪Q = insert e (insert f H) := by
        dsimp only [Q]
        rw [Finset.union_insert,Finset.union_singleton]
      refine ⟨T.twoEdgeComposition e f,T.twoEdgeComposition_legal he hf,?_⟩
      intro s t hr
      by_cases hd : T.distance (insert e (insert f H)) s t < T.distance H s t
      · have hd' : T.distance (H∪Q) s t < T.distance H s t := hstate ▸ hd
        obtain ⟨a,ha,b,hb,hab,hvalue⟩ := T.batch_improvement_has_composed_candidate
          hH hQ hgood hr hd'
        rw [hstate] at hvalue
        rcases T.possible_composite_of_pair he hf ha hb hab with ha | ha | ha
        · rw [ha] at hvalue
          exact (min_le_left _ _).trans hvalue
        · rw [ha] at hvalue
          exact (min_le_right _ _).trans ((min_le_left _ _).trans hvalue)
        · rw [ha] at hvalue
          exact (min_le_right _ _).trans ((min_le_right _ _).trans hvalue)
      · exact (min_le_left _ _).trans
          ((T.distance_antitone s t (Finset.subset_insert _ _)).trans (Nat.le_of_not_gt hd))
    · refine ⟨e,he,?_⟩
      intro s t _
      rw [Finset.insert_comm e f,T.distance_eq_of_internal_candidate (insert e H) hf hfhead]
      exact min_le_left _ _
  · refine ⟨e,he,?_⟩
    intro s t _
    rw [T.distance_eq_of_internal_candidate (insert f H) he hehead]
    exact (min_le_right _ _).trans (min_le_left _ _)

/-- After adding a legal edge, every prospective marginal is bounded by
its old value and that of one old composed candidate. -/
theorem marginal_after_insert_le_two_old {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {e f : V × V} (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G) :
    ∃ g ∈ candidates T.G,
      T.potential (insert f H) - T.potential (insert e (insert f H)) ≤
        (T.potential H - T.potential (insert e H)) +
        (T.potential H - T.potential (insert g H)) := by
  obtain ⟨g,hg,hmin⟩ := T.two_insertions_distance_lower_bound hH he hf
  refine ⟨g,hg,?_⟩
  rw [T.potential_drop_sum,T.potential_drop_sum,T.potential_drop_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro st hi
  obtain ⟨s,t⟩ := st
  change T.distance (insert f H) s t - T.distance (insert e (insert f H)) s t ≤
    (T.distance H s t - T.distance (insert e H) s t) +
    (T.distance H s t - T.distance (insert g H) s t)
  have h := hmin s t (T.important_spec hi).1
  have hle : T.distance (insert f H) s t ≤ T.distance H s t :=
    T.distance_antitone s t (Finset.subset_insert _ _)
  omega

theorem next_gain_le_twice_maximum {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {e f : V × V} (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (M : ℕ) (hcap : ∀ a ∈ candidates T.G, T.potential H - T.potential (insert a H) ≤ M) :
    T.potential (insert f H) - T.potential (insert e (insert f H)) ≤ 2*M := by
  obtain ⟨g,hg,h⟩ := T.marginal_after_insert_le_two_old hH he hf
  calc
    _ ≤ M+M := h.trans (Nat.add_le_add (hcap e he) (hcap g hg))
    _ = _ := by omega

/-- A batch of $k$ positive-gain choices cannot amplify the old
maximum by more than $(k+1)^2$, even if the choices cooperate. -/
theorem post_batch_gain_le_quadratic_maximum {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ candidates T.G)
    (hhead : ∀ a ∈ Q, T.replacementHead a) {e : V × V} (he : e ∈ candidates T.G)
    (M : ℕ) (hcap : ∀ a ∈ candidates T.G, T.potential H - T.potential (insert a H) ≤ M) :
    T.potential (H∪Q) - T.potential (insert e (H∪Q)) ≤ (Q.card+1)^2*M := by
  classical
  by_cases hgood : T.replacementHead e
  · have hlegal : insert e Q ⊆ candidates T.G := Finset.insert_subset he hQ
    have hnew : ∀ a ∈ insert e Q, T.replacementHead a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hgood
      · exact hhead a ha
    have hstate : H∪insert e Q = insert e (H∪Q) := Finset.union_insert _ _ _
    have hbatch := T.batch_drop_le_composition_sum hH hlegal hnew
    rw [hstate] at hbatch
    calc
      _ ≤ T.potential H - T.potential (insert e (H∪Q)) :=
        Nat.sub_le_sub_right (T.potential_antitone Finset.subset_union_left) _
      _ ≤ ∑ _ ∈ T.batchCompositions (insert e Q), M :=
        hbatch.trans (Finset.sum_le_sum (fun a ha => hcap a (T.batchCompositions_legal hlegal ha)))
      _ = (T.batchCompositions (insert e Q)).card*M := by simp
      _ ≤ _ := Nat.mul_le_mul_right M ((T.batchCompositions_card_le _).trans
        (Nat.pow_le_pow_left (Finset.card_insert_le _ _) 2))
  · rw [T.potential_eq_of_internal_candidate (H∪Q) he hgood,Nat.sub_self]
    exact Nat.zero_le _

end GreedyShortcuts.ChainDistance.Context
