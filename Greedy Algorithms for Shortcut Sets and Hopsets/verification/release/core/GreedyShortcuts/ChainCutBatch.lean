import GreedyShortcuts.ChainPrefixSavings

/-! A legal path crosses a downward-closed set at most once. A batch
of darts crossing one such cut has its savings on each pair realized
by a single member. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem new_dart_mem_batch {H Q : Finset (V × V)} {s u v : V}
    (hnew : T.graph (H∪Q) s u v) (hold : ¬ T.graph H s u v) : (u,v)∈Q := by
  rcases hnew.1 with h | h
  · exact (hold ⟨Or.inl h,hnew.2⟩).elim
  rcases Finset.mem_union.mp h with hbase | hJ
  · exact (hold ⟨Or.inr (Finset.mem_union_left _ hbase),hnew.2⟩).elim
  rcases Finset.mem_union.mp hJ with hH | hQ
  · exact (hold ⟨Or.inr (Finset.mem_union_right _ hH),hnew.2⟩).elim
  · exact hQ

private theorem support_outside {R : V → V → Prop} {S : V → Prop}
    (hdown : ∀ a b, R a b → S b → S a) {u v : V} (p : DWalk u v)
    (hp : Allowed R p) (hu : ¬S u) :
    ∀ x ∈ p.support, ¬S x := by
  induction p with
  | nil =>
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact hu
  | @cons u w v h p ih =>
    obtain ⟨ha,hp'⟩ := (allowed_cons _ h p).mp hp
    have hnot : ¬S w := fun hw => hu (hdown u w ha hw)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact ih hp' hnot x hx

private theorem crossing_darts_eq {R : V → V → Prop} {S : V → Prop}
    (hdown : ∀ a b, R a b → S b → S a) {u v : V} (p : DWalk u v)
    (hp : Allowed R p) {d e : (⊤ : SimpleGraph V).Dart}
    (hd : d∈p.darts) (he : e∈p.darts)
    (hsd : S d.fst ∧ ¬S d.snd) (hse : S e.fst ∧ ¬S e.snd) : d=e := by
  induction p with
  | nil => simp at hd
  | @cons u w v h p ih =>
    obtain ⟨_,hp'⟩ := (allowed_cons _ h p).mp hp
    rw [Walk.darts_cons,List.mem_cons] at hd he
    rcases hd with hd | hd <;> rcases he with he | he
    · exact hd.trans he.symm
    · subst d
      exact (support_outside hdown p hp' hsd.2 e.fst
        (p.dart_fst_mem_support_of_mem_darts he) hse.1).elim
    · subst e
      exact (support_outside hdown p hp' hse.2 d.fst
        (p.dart_fst_mem_support_of_mem_darts hd) hsd.1).elim
    · exact ih hp' hd he

/-- If a legal batch crossing a downward-closed cut improves a demand,
one member attains the same new distance for that original source. -/
theorem cut_batch_attainment {H Q : Finset (V × V)}
    (hH : H⊆candidates T.G) (hQ : Q⊆candidates T.G) {S : V → Prop} {s t : V}
    (hdown : ∀ a b, Reachable T.G a b → S b → S a)
    (hcross : ∀ f ∈ Q, S f.1 ∧ ¬S f.2) (hr : Reachable T.G s t)
    (hdrop : T.distance (H∪Q) s t < T.distance H s t) :
    ∃ f ∈ Q, T.distance (insert f H) s t = T.distance (H∪Q) s t := by
  classical
  obtain ⟨p,hp,hmin⟩ := T.distance_spec (H∪Q) hr
  have hn : ¬ Allowed (T.graph H s) p :=
    fun hpold => (Nat.not_lt_of_ge ((T.distance_le_walk H hr p hpold).trans_eq hmin)) hdrop
  obtain ⟨d,hd,hbad⟩ : ∃ d ∈ p.darts, ¬ T.graph H s d.fst d.snd := by
    by_contra hex
    exact hn (fun d hd => of_not_not (fun he => hex ⟨d,hd,he⟩))
  have hmem := T.new_dart_mem_batch (hp d hd) hbad
  have hins : insert d.toProd H ⊆ H∪Q :=
    Finset.insert_subset (Finset.mem_union_right _ hmem) Finset.subset_union_left
  have hlegal := T.augmentation_legal (Finset.union_subset hH hQ)
  have hdown' : ∀ a b, T.graph (H∪Q) s a b → S b → S a :=
    fun a b hab hb => hdown a b
      ((reachable_augment_iff T.G _ hlegal a b).mp (reachable_edge hab.1)) hb
  have hsp : Allowed (T.graph (insert d.toProd H) s) p := by
    intro a ha
    by_cases hab : T.graph H s a.fst a.snd
    · exact T.graph_mono (Finset.subset_insert _ _) _ _ _ hab
    · have haa := T.new_dart_mem_batch (hp a ha) hab
      have heq := crossing_darts_eq hdown' p hp ha hd (hcross a.toProd haa) (hcross d.toProd hmem)
      subst a
      exact ⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),(hp d hd).2⟩
  exact ⟨d.toProd,hmem,
    ((T.distance_le_walk _ hr p hsp).trans_eq hmin).antisymm (T.distance_antitone s t hins)⟩

/-- Summing the real per-demand improvements from a batch crossing the cut
costs at most the sum of its one-edge marginals at the old state. -/
theorem cut_batch_drop_le_sum {H Q : Finset (V × V)}
    (hH : H⊆candidates T.G) (hQ : Q⊆candidates T.G) {S : V → Prop}
    (hdown : ∀ a b, Reachable T.G a b → S b → S a)
    (hcross : ∀ f ∈ Q, S f.1 ∧ ¬S f.2) :
    T.potential H-T.potential (H∪Q) ≤
      ∑ f ∈ Q, (T.potential H-T.potential (insert f H)) := by
  have hsum : T.potential H-T.potential (H∪Q) =
      ∑ st ∈ T.important, (T.distance H st.1 st.2-T.distance (H∪Q) st.1 st.2) :=
    (Finset.sum_tsub_distrib _
      (fun st _ => T.distance_antitone st.1 st.2 Finset.subset_union_left)).symm
  rw [hsum]
  calc
    _ ≤ ∑ st ∈ T.important, ∑ f ∈ Q,
        (T.distance H st.1 st.2-T.distance (insert f H) st.1 st.2) := by
      apply Finset.sum_le_sum
      intro st hs
      by_cases hd : T.distance (H∪Q) st.1 st.2 < T.distance H st.1 st.2
      · obtain ⟨f,hf,heq⟩ := T.cut_batch_attainment hH hQ hdown hcross (T.important_spec hs).1 hd
        rw [← heq]
        exact Finset.single_le_sum (f := fun g => T.distance H st.1 st.2 -
          T.distance (insert g H) st.1 st.2) (fun _ _ => Nat.zero_le _) hf
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hd)]
        exact Nat.zero_le _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← T.potential_drop_sum]

end GreedyShortcuts.ChainDistance.Context
