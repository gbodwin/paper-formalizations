import GreedyShortcuts.ChainMaximumGainGrowth
import GreedyShortcuts.ChainPhaseRecharge

/-! Prospective savings can appear even while the actual raw potential
shrinks. For one fixed candidate, fresh threshold cells have a distinct
budget and any one-round creation is dominated by a single old chord. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Fixed important-pair thresholds that a candidate would cross at
this actual state. -/
noncomputable def candidateThresholds (H : Finset (V × V)) (e : V × V) (L : ℕ) :
    Finset ((V × V) × ℕ) :=
  T.thresholds H L \ T.thresholds (insert e H) L

theorem candidateThresholds_card {H : Finset (V × V)} (e : V × V) {L : ℕ}
    (h : T.stopped L H) :
    (T.candidateThresholds H e L).card = T.potential H - T.potential (insert e H) := by
  have hnext := T.stopped_mono L (Finset.subset_insert e H) h
  unfold candidateThresholds
  rw [Finset.card_sdiff_of_subset (T.thresholds_antitone L (Finset.subset_insert e H)),
    T.thresholds_card_eq_potential h,T.thresholds_card_eq_potential hnext]

theorem candidateThresholds_le_raw (H : Finset (V × V)) (e : V × V) (L : ℕ) :
    (T.candidateThresholds H e L).card ≤ T.potential H - T.potential (insert e H) := by
  let K := max L (Fintype.card I)
  have hK : T.stopped K H := fun st _ =>
    (T.distance_le_chains H st.1 st.2).trans (le_max_right _ _)
  rw [← T.candidateThresholds_card e hK]
  apply Finset.card_le_card
  intro pk hp
  obtain ⟨hH,hn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hH
  obtain ⟨hi,hr⟩ := Finset.mem_product.mp hp
  have hlarge : pk ∈ T.important.product (Finset.range K) :=
    Finset.mem_product.mpr ⟨hi,Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le (le_max_left _ _))⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hlarge,hd⟩,
    fun he => hn (Finset.mem_filter.mpr ⟨hp,(Finset.mem_filter.mp he).2⟩)⟩

/-- Every newly available cell spends one distinct deletion from the
distance account in which the fixed candidate is included. -/
theorem new_candidate_thresholds_subset {H J : Finset (V × V)} (hHJ : H ⊆ J)
    (e : V × V) (L : ℕ) :
    T.candidateThresholds J e L \ T.candidateThresholds H e L ⊆
      T.thresholds (insert e H) L \ T.thresholds (insert e J) L := by
  intro pk hp
  obtain ⟨hgain,hbefore⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hJ,hno⟩ := Finset.mem_sdiff.mp hgain
  refine Finset.mem_sdiff.mpr ⟨?_,hno⟩
  by_contra he
  exact hbefore (Finset.mem_sdiff.mpr ⟨T.thresholds_antitone L hHJ hJ,he⟩)

theorem sum_new_candidate_thresholds_le (H : ℕ → Finset (V × V))
    (hH : Monotone H) (e : V × V) (L r : ℕ) :
    (∑ i ∈ Finset.range r,
      (T.candidateThresholds (H (i+1)) e L \ T.candidateThresholds (H i) e L).card) ≤
      (T.thresholds (insert e (H 0)) L).card - (T.thresholds (insert e (H r)) L).card := by
  have hanti : Antitone (fun i => T.thresholds (insert e (H i)) L) :=
    fun _ _ hij => T.thresholds_antitone L (Finset.insert_subset_insert _ (hH hij))
  rw [← total_deletions _ hanti]
  exact Finset.sum_le_sum (fun i _ => Finset.card_le_card
    (T.new_candidate_thresholds_subset (hH (Nat.le_succ i)) e L))

/-- The fresh prospective thresholds after one insertion are contained
in the old thresholds paid by a single composed candidate. This is a
set inclusion, without subtracting any declining old marginal cells. -/
theorem new_candidate_thresholds_subset_composed {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {e f : V × V} (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (L : ℕ) : ∃ g ∈ candidates T.G,
      T.candidateThresholds (insert f H) e L \ T.candidateThresholds H e L ⊆
        T.candidateThresholds H g L := by
  obtain ⟨g,hg,hbound⟩ := T.two_insertions_distance_lower_bound hH he hf
  refine ⟨g,hg,?_⟩
  intro pk hp
  obtain ⟨hafter,_⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hJ,_⟩ := Finset.mem_sdiff.mp hafter
  obtain ⟨heOld,heNew⟩ :=
    Finset.mem_sdiff.mp (T.new_candidate_thresholds_subset (Finset.subset_insert f H) e L hp)
  have hmem := (Finset.mem_filter.mp hJ).1
  have hpair := (Finset.mem_product.mp hmem).1
  have hegt := (Finset.mem_filter.mp heOld).2
  have hfgt := (Finset.mem_filter.mp hJ).2
  have hd : T.distance (insert e (insert f H)) pk.1.1 pk.1.2 ≤ pk.2 :=
    Nat.le_of_not_gt (fun h => heNew (Finset.mem_filter.mpr ⟨hmem,h⟩))
  have hle := (hbound pk.1.1 pk.1.2 (T.important_spec hpair).1).trans hd
  have hcomp : T.distance (insert g H) pk.1.1 pk.1.2 ≤ pk.2 := by omega
  exact Finset.mem_sdiff.mpr ⟨T.thresholds_antitone L (Finset.subset_insert f H) hJ,
    fun hx => (not_lt_of_ge hcomp) (Finset.mem_filter.mp hx).2⟩

/-- At the phase distance scale, fresh cells for any one prospective
candidate are bounded by the raw gain of the actual maximizing round. -/
theorem new_candidate_thresholds_le_maximum {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {e f : V × V} (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (L M : ℕ)
    (hcap : ∀ a ∈ candidates T.G, T.potential H - T.potential (insert a H) ≤ M) :
    (T.candidateThresholds (insert f H) e L \ T.candidateThresholds H e L).card ≤ M := by
  obtain ⟨g,hg,hgsub⟩ := T.new_candidate_thresholds_subset_composed hH he hf L
  exact (Finset.card_le_card hgsub).trans ((T.candidateThresholds_le_raw H g L).trans (hcap g hg))

end GreedyShortcuts.ChainDistance.Context
