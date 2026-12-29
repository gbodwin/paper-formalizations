import GreedyShortcuts.ChainRankStripCounting
import GreedyShortcuts.ChainAdmittedDartPrice

/-! Ancestors that can still reach a terminal under its original source filter. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Keep only important entries with a suffix admitted in the current
original source filter. -/
noncomputable def admittedRootCone (H : Finset (V × V)) (s t : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (s,w) ∈ T.important ∧ Reachable (T.graph H s) w t

theorem mem_admittedRootCone {H : Finset (V × V)} {s t w : V} :
    w ∈ T.admittedRootCone H s t ↔
      (s,w) ∈ T.important ∧ Reachable (T.graph H s) w t := by
  classical
  simp [admittedRootCone]

noncomputable def admittedRankCut (H : Finset (V × V)) (s t : V) (i : ℕ) : Finset V := by
  classical
  exact (T.admittedRootCone H s t).filter (fun u => T.distance H s u = i)

/-- Sources on the fixed cut that can reach a particular later entry. -/
noncomputable def admittedRankPopulation (H : Finset (V × V)) (s t : V) (i : ℕ) (v : V) : Finset V := by
  classical
  exact (T.admittedRankCut H s t i).filter (fun u => Reachable (T.graph H s) u v)

theorem admittedRankPopulation_mono {H : Finset (V × V)} {s t v w : V} (i : ℕ)
    (hwv : Reachable (T.graph H s) w v) :
    T.admittedRankPopulation H s t i w ⊆ T.admittedRankPopulation H s t i v := by
  classical
  intro u hu
  obtain ⟨hcut,hreach⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hcut,reachable_trans hreach hwv⟩

theorem admittedRankPopulation_nonempty {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t v : V} (hv : v ∈ T.admittedRootCone H s t) {i : ℕ} (hi : 0 < i)
    (hiv : i ≤ T.distance H s v) :
    (T.admittedRankPopulation H s t i v).Nonempty := by
  classical
  obtain ⟨hip,hvt⟩ := T.mem_admittedRootCone.mp hv
  obtain ⟨u,hu,hlevel,huv⟩ := T.rank_cut_admitted_ancestor hH (T.important_spec hip).1 hi hiv
  have hc := T.mem_admittedRootCone.mpr ⟨hu,reachable_trans huv hvt⟩
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc,hlevel⟩,huv⟩⟩

/-- Different exact root ranks use disjoint portions of the fixed cone. -/
theorem admittedRankCuts_card_sum_le (H : Finset (V × V)) (s t : V) (ranks : Finset ℕ) :
    (∑ i ∈ ranks, (T.admittedRankCut H s t i).card) ≤ (T.admittedRootCone H s t).card := by
  classical
  have hd : (ranks : Set ℕ).PairwiseDisjoint (T.admittedRankCut H s t) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  exact (Finset.mem_filter.mp hi).1

theorem admittedRootCone_subset_original {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    (s t : V) : T.admittedRootCone H s t ⊆ T.rootHeadCone s t := by
  intro w hw
  obtain ⟨hi,q,hq⟩ := T.mem_admittedRootCone.mp hw
  exact T.mem_rootHeadCone_iff.mpr
    ⟨hi,T.reachable_from_walk_start hH q hq q.end_mem_support,T.important_covered hi⟩

theorem admittedRootCone_card_le_labels {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    (s t : V) : (T.admittedRootCone H s t).card ≤ Fintype.card I :=
  (Finset.card_le_card (T.admittedRootCone_subset_original hH s t)).trans
    (T.rootHeadCone_card_le_labels s t)

theorem admittedRootCone_mono {H J : Finset (V × V)} (hHJ : H ⊆ J) (s t : V) :
    T.admittedRootCone H s t ⊆ T.admittedRootCone J s t := by
  intro w hW
  obtain ⟨hImportant,p,hp⟩ := T.mem_admittedRootCone.mp hW
  exact T.mem_admittedRootCone.mpr ⟨hImportant,p,allowed_mono (T.graph_mono hHJ s) hp⟩

/-- An insertion that reaches the old admitted cone adds precisely the
old admitted ancestors of its tail, including for uncovered endpoints. -/
theorem mem_admittedRootCone_insert_iff {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s w t u v : V} (he : (u,v) ∈ candidates T.G) :
    w ∈ T.admittedRootCone (insert (u,v) H) s t ↔
      w ∈ T.admittedRootCone H s t ∨ (w ∈ T.admittedRootCone H s u ∧
        T.graph (insert (u,v) H) s u v ∧ Reachable (T.graph H s) v t) := by
  constructor
  · intro hw
    by_cases hOld : w ∈ T.admittedRootCone H s t
    · exact Or.inl hOld
    · obtain ⟨hImportant,p,hp⟩ := T.mem_admittedRootCone.mp hw
      have hNot : ¬ Allowed (T.graph H s) p :=
        fun h => hOld (T.mem_admittedRootCone.mpr ⟨hImportant,p,h⟩)
      obtain ⟨a,b,_,l,r,_,hl,hab,hnab,hr⟩ := first_disallowed_decomposition p hp hNot
      have hEq : (a,b) = (u,v) := by
        rcases hab.1 with hG | hAug
        · exact (hnab ⟨Or.inl hG,hab.2⟩).elim
        obtain hBase | hInserted := Finset.mem_union.mp hAug
        · exact (hnab ⟨Or.inr (Finset.mem_union_left H hBase),hab.2⟩).elim
        obtain hNew | hOld := Finset.mem_insert.mp hInserted
        · exact hNew
        · exact (hnab ⟨Or.inr (Finset.mem_union_right T.base hOld),hab.2⟩).elim
      have ha : a = u := congrArg Prod.fst hEq
      have hb : b = v := congrArg Prod.snd hEq
      subst a
      subst b
      have hSingle : ({(u,v)} : Finset (V × V)) ⊆ candidates T.G :=
        Finset.singleton_subset_iff.mpr he
      have hHeads : ∀ e ∈ ({(u,v)} : Finset (V × V)), Reachable T.G e.2 v := by
        intro e hMem
        rw [Finset.mem_singleton.mp hMem]
        exact reachable_refl T.G _
      have hAllowed : Allowed (T.graph (H ∪ {(u,v)}) s) r := by
        simpa only [Finset.union_singleton] using hr
      have hSuffix := (T.allowed_suffix_union_iff_of_earlier_heads hH hSingle hHeads r).mp hAllowed
      exact Or.inr ⟨T.mem_admittedRootCone.mpr ⟨hImportant,l,hl⟩,hab,r,hSuffix⟩
  · rintro (hw | ⟨hw,hDart,r,hr⟩)
    · exact T.admittedRootCone_mono (Finset.subset_insert _ _) s t hw
    · obtain ⟨hImportant,l,hl⟩ := T.mem_admittedRootCone.mp hw
      have h : (⊤ : SimpleGraph V).Adj u v := by
        simpa using (mem_candidates T.G _).mp he |>.1
      have hMono := T.graph_mono (Finset.subset_insert (u,v) H) s
      exact T.mem_admittedRootCone.mpr ⟨hImportant,l.append (.cons h r),
        (allowed_append _ l (.cons h r)).mpr
          ⟨allowed_mono hMono hl,(allowed_cons _ h r).mpr ⟨hDart,allowed_mono hMono hr⟩⟩⟩

/-- A fixed source and terminal have at most one strict growth event per
previously absent chain entry, even if a single event admits many entries. -/
theorem admittedRootCone_growth_budget (H : ℕ → Finset (V × V)) (s t : V) (steps : ℕ)
    (hMono : Monotone H) (hLegal : H steps ⊆ candidates T.G) :
    (T.admittedRootCone (H 0) s t).card +
      ((Finset.range steps).filter (fun i =>
        (T.admittedRootCone (H i) s t).card < (T.admittedRootCone (H (i+1)) s t).card)).card
      ≤ Fintype.card I := by
  classical
  let size (i : ℕ) := (T.admittedRootCone (H i) s t).card
  have hSize : Monotone size := fun _ _ h =>
    Finset.card_le_card (T.admittedRootCone_mono (hMono h) s t)
  have hBudget (j : ℕ) :
      size 0 + ((Finset.range j).filter (fun i => size i < size (i+1))).card ≤ size j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hLe : size j ≤ size (j+1) := hSize (Nat.le_succ j)
      rw [Finset.range_add_one,Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · omega
  exact (hBudget steps).trans (T.admittedRootCone_card_le_labels hLegal s t)

end GreedyShortcuts.ChainDistance.Context
