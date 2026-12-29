import GreedyShortcuts.ChainLatestTailEnvelope
import Mathlib.Data.Fintype.Prod

/-! Individual live thresholds have many distinct covered comparison
edges. A threshold can keep its old witnesses until it is deleted. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset SimpleGraph ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

private theorem unsaturated_of_entry_gap_one {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u v : V} (hsu : (s,u) ∈ T.important) (hsv : (s,v) ∈ T.important)
    (huv : (u,v) ∈ T.important) (hgap : T.distance H s u+1 < T.distance H s v) :
    (u,v) ∈ T.unsaturated H := by
  classical
  refine Finset.mem_filter.mpr ⟨huv,?_⟩
  by_contra hn
  change ¬ T.endpointFloor u v < T.distance H u v at hn
  have hsat : T.distance H u v = T.endpointFloor u v :=
    Nat.le_antisymm (by omega) (T.endpointFloor_le_distance H (T.important_spec huv).1)
  obtain ⟨q,hq,hqc⟩ := T.distance_spec H (T.important_spec huv).1
  obtain ⟨p,hp,hpc⟩ := T.distance_spec H (T.important_spec hsu).1
  have hqs := T.saturated_route_transfer hsu hsv huv q hq (hqc.trans hsat)
  have hall := (allowed_append _ p q).mpr ⟨hp,hqs⟩
  have hd := T.distance_le_walk H (T.important_spec hsv).1 (p.append q) hall
  have hjoin := T.count_append_exact hH p q hall
  obtain ⟨c,hc⟩ := T.important_covered hsu
  simp only [hc,Option.toFinset_some,Finset.card_singleton,hpc,hqc,hsat] at hjoin
  have hf := T.endpointFloor_le_two u v
  omega

noncomputable def latestOfferingEdges (H : Finset (V × V)) (s t : V) (j : ℕ) :
    Finset (V × V) := by
  classical
  exact (T.latestTailChoices H).filter (fun e => T.distance (insert e H) s t ≤ j)

/-- A live level \(j\) on an important demand has at least \(\binom{j}{2}\)
different latest-tail comparisons offering it. The two positive integers
describe the retained prefix and suffix lengths in the unchanged filter. -/
theorem latest_offering_edges_card_lower {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) {j : ℕ} (hj : j < T.distance H s t) :
    Nat.choose j 2 ≤ (T.latestOfferingEdges H s t j).card := by
  classical
  obtain ⟨p,hp,hmin⟩ := T.distance_spec H (T.important_spec hst).1
  let M := T.count p
  have hjM : j < M := by simpa only [M,hmin] using hj
  have hlevels (i : Fin M) :
      ∃ a, a ≤ p.length ∧ T.count (p.take a) = i.val+1 ∧ (s,p.getVert a) ∈ T.important := by
    exact T.exists_entry_level hH p hp (i.val+1) (by omega) (by dsimp only [M] at i; omega)
  choose position hpos using hlevels
  let vertex := fun i : Fin M => p.getVert (position i)
  have hrank (i : Fin M) : T.count (p.take (position i)) = i.val+1 := (hpos i).2.1
  have hdist (i : Fin M) : T.distance H s (vertex i) = i.val+1 :=
    (T.minimum_take hH p hp hmin (position i)).symm.trans (hrank i)
  have hvertex : Function.Injective vertex := by
    intro a b hab
    have heq := congrArg (T.distance H s) hab
    rw [hdist,hdist] at heq
    exact Fin.ext (by omega)
  have hlabel : Function.Injective (fun a : Fin M => label T.chains (vertex a)) := by
    intro a b hab
    apply hvertex
    exact (T.important_spec (hpos a).2.2).2.symm.trans
      ((first_constant T.chains s _ _ hab).trans (T.important_spec (hpos b).2.2).2)
  let P := (Finset.univ : Finset (Fin j × Fin j)).filter (fun xy => xy.1 < xy.2)
  have hP : P.card = Nat.choose j 2 := by
    simpa only [P,Fintype.card_fin] using Fintype.card_product_filter_lt (α := Fin j)
  let early (pair : P) : Fin M := ⟨pair.val.1.val,by have h := pair.val.1.isLt; omega⟩
  let late (pair : P) : Fin M := ⟨M-j+pair.val.2.val,by have h := pair.val.2.isLt; omega⟩
  have hmove (pair : P) : ∃ z, (z,vertex (late pair)) ∈ T.latestOfferingEdges H s t j ∧
      label T.chains z = label T.chains (vertex (early pair)) := by
    let a := early pair
    let b := late pair
    have hab : pair.val.1.val < pair.val.2.val := (Finset.mem_filter.mp pair.property).2
    have hgap : a.val+1 < b.val := by
      change pair.val.1.val+1 < M-j+pair.val.2.val
      omega
    have hordered : position a ≤ position b :=
      (T.level_positions_strictMono p M position hrank).monotone (by change a.val ≤ b.val; omega)
    have hne : vertex a ≠ vertex b := by
      intro h
      have he := congrArg Fin.val (hvertex h)
      omega
    let seg := segment p (position a) (position b) hordered
    have hseg : Allowed (T.graph H s) seg := allowed_subwalk hp (segment_isSubwalk p _ _ hordered)
    have hleg : (vertex a,vertex b) ∈ candidates T.G := T.interior_candidate hH seg hseg hne
    have hsa := (hpos a).2.2
    have hsb := (hpos b).2.2
    have hab' := T.important_inherits hsb (T.important_spec hsa).1 ((mem_candidates T.G _).mp hleg).2
    have hgap' : T.distance H s (vertex a)+1 < T.distance H s (vertex b) := by
      rw [hdist,hdist]
      omega
    have hunsat := T.unsaturated_of_entry_gap_one hH hsa hsb hab' hgap'
    obtain ⟨c,hc⟩ := T.important_covered hsa
    obtain ⟨d,hd⟩ := T.important_covered hsb
    have hall : Allowed (T.graph H s)
        (((p.take (position a)).append seg).append (p.drop (position b))) := by
      simpa only [seg,take_append_segment p hordered,Walk.append_take_drop_eq] using hp
    have hcovered : label T.chains (p.getVert (position a)) ≠ none :=
      Option.ne_none_iff_exists'.mpr ⟨c,hc⟩
    have hnew := T.insertion_route_bound hH (p.take (position a)) seg (p.drop (position b)) hall
      hcovered hsb hne
    have hsuffix := T.count_append_exact hH (p.take (position b)) (p.drop (position b))
      (by simpa only [Walk.append_take_drop_eq] using hp)
    rw [Walk.append_take_drop_eq,hrank] at hsuffix
    change label T.chains (p.getVert (position b)) = some d at hd
    simp only [hd,Option.toFinset_some,Finset.card_singleton] at hsuffix
    rw [hrank] at hnew
    change M+1=b.val+1+T.count (p.drop (position b)) at hsuffix
    change T.distance (insert (vertex a,vertex b) H) s t ≤ a.val+1+T.count (p.drop (position b)) at hnew
    have hcap : T.distance (insert (vertex a,vertex b) H) s t ≤ j := by
      dsimp only [a,b,early,late] at hsuffix hnew ⊢
      omega
    obtain ⟨z,hz,hcolor,hbetter⟩ := T.latest_covered_tail_comparison hH hst hunsat
      (by simp [hc]) (hcap.trans_lt hj)
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,hbetter.trans hcap⟩,hcolor⟩
  choose latest hlatest using hmove
  let f : P → V × V := fun pair => (latest pair,vertex (late pair))
  have hf : Function.Injective f := by
    intro a b he
    have htail : latest a = latest b := congrArg Prod.fst he
    have hhead : vertex (late a) = vertex (late b) := congrArg Prod.snd he
    have hleft : early a = early b := hlabel
      ((hlatest a).2.symm.trans (htail ▸ (hlatest b).2))
    have hfirst := congrArg (fun i : Fin M => i.val) hleft
    change a.val.1.val = b.val.1.val at hfirst
    have hright := congrArg Fin.val (hvertex hhead)
    change M-j+a.val.2.val = M-j+b.val.2.val at hright
    exact Subtype.ext (Prod.ext (Fin.ext hfirst) (Fin.ext (by omega)))
  have hsub : Finset.univ.image f ⊆ T.latestOfferingEdges H s t j := by
    intro e he
    obtain ⟨pair,_,rfl⟩ := Finset.mem_image.mp he
    exact (hlatest pair).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe,hP] at hcard
  exact hcard

/-- A comparison offering a cell now still offers it at a later state
while the actual distance remains above that threshold. -/
theorem latest_offering_edges_persist {H J : Finset (V × V)}
    (hJ : J ⊆ candidates T.G) (hHJ : H ⊆ J) {s t : V}
    (hst : (s,t) ∈ T.important) {j : ℕ} (hj : j < T.distance J s t) :
    T.latestOfferingEdges H s t j ⊆ T.latestOfferingEdges J s t j := by
  classical
  intro e he
  obtain ⟨hm,hbound⟩ := Finset.mem_filter.mp he
  have hnew : T.distance (insert e J) s t ≤ j :=
    (T.distance_antitone s t (Finset.insert_subset_insert _ hHJ)).trans hbound
  have hpos := T.positive_potential_of_important_distance_drop e hst (hnew.trans_lt hj)
  obtain ⟨_,hu,hlast⟩ := Finset.mem_filter.mp hm
  obtain ⟨c,hc⟩ := T.important_covered (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨T.positive_covered_choice hJ (T.latestTailChoices_legal H hm) (by simp [hc]) hpos,hu,hlast⟩,hnew⟩

/-- The witnesses for a still-live cell cannot be edges installed
anywhere in the intervening augmentation. -/
theorem latest_offering_edges_disjoint_installed {H J : Finset (V × V)}
    (hJ : J ⊆ candidates T.G) (hHJ : H ⊆ J) {s t : V}
    (hst : (s,t) ∈ T.important) {j : ℕ} (hj : j < T.distance J s t) :
    Disjoint (T.latestOfferingEdges H s t j) J := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hin
  have hkeep := (Finset.mem_filter.mp (T.latest_offering_edges_persist hJ hHJ hst hj he)).2
  rw [Finset.insert_eq_of_mem hin] at hkeep
  exact (Nat.not_le_of_gt hj) hkeep

/-- A persistent high threshold keeps its count of reserved comparisons
through a subsequence of actual maximizing retirements. -/
theorem latest_retirement_budget_with_live_cell (H : ℕ → Finset (V × V))
    (hmono : Monotone H) (r : ℕ) (hr : H r ⊆ candidates T.G)
    (B : Finset ℕ) (hB : B ⊆ Finset.range r)
    (hspent : ∀ i ∈ B, (T.latestTailChoices (H i) \ T.latestTailChoices (H (i+1))).Nonempty)
    {s t : V} (hst : (s,t) ∈ T.important) {j : ℕ} (hj : j < T.distance (H r) s t) :
    B.card + Nat.choose j 2 ≤ (T.latestTailChoices (H 0)).card := by
  have hret := T.latest_retirement_budget H hmono r B hB hspent
  have hbound := T.latest_offering_edges_card_lower hr hst hj
  have hsub : T.latestOfferingEdges (H r) s t j ⊆ T.latestTailChoices (H r) := by
    classical
    exact Finset.filter_subset _ _
  exact (Nat.add_le_add_left (hbound.trans (Finset.card_le_card hsub)) _).trans hret

private theorem sum_choose_two (n : ℕ) :
    (∑ j ∈ Finset.range n, Nat.choose j 2) = Nat.choose n 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ]
    exact Nat.add_comm _ _

private theorem sum_thresholds_crossed {m n : ℕ} (hn : n ≤ m) :
    (∑ j ∈ Finset.range m, (if n ≤ j then (1 : ℕ) else 0)) = m-n := by
  have heq : (Finset.range m).filter (fun j => n ≤ j) = Finset.range m \ Finset.range n := by
    ext j
    simp
  rw [← Finset.sum_filter,heq]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Finset.card_sdiff_of_subset (Finset.range_mono hn),Finset.card_range,Finset.card_range]
  rfl

/-- Summing the independent threshold incidences yields the exact
binomial moment with the same raw maximum and comparison count. -/
theorem latestTail_binomial_moment {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (M : ℕ)
    (hcap : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) ≤ M) :
    (∑ st ∈ T.important, Nat.choose (T.distance H st.1 st.2) 3) ≤
      (T.latestTailChoices H).card*M := by
  classical
  let K := T.latestTailChoices H
  let d := fun st : V × V => T.distance H st.1 st.2
  let after := fun e (st : V × V) => T.distance (insert e H) st.1 st.2
  have hcount (st : V × V) (j : ℕ) :
      (T.latestOfferingEdges H st.1 st.2 j).card =
        ∑ e ∈ K, (if after e st ≤ j then 1 else 0) := by
    simp [latestOfferingEdges,K,after]
  calc
    _ = ∑ st ∈ T.important, ∑ j ∈ Finset.range (d st), Nat.choose j 2 := by
      simp only [sum_choose_two,d]
    _ ≤ ∑ st ∈ T.important, ∑ j ∈ Finset.range (d st),
        ∑ e ∈ K, (if after e st ≤ j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro st hst
      apply Finset.sum_le_sum
      intro j hj
      rw [← hcount]
      exact T.latest_offering_edges_card_lower hH hst (Finset.mem_range.mp hj)
    _ = ∑ st ∈ T.important, ∑ e ∈ K, ∑ j ∈ Finset.range (d st),
        (if after e st ≤ j then 1 else 0) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ e ∈ K, (T.potential H - T.potential (insert e H)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [T.potential_drop_sum]
      apply Finset.sum_congr rfl
      intro st _
      exact sum_thresholds_crossed (T.distance_antitone st.1 st.2 (Finset.subset_insert e H))
    _ ≤ ∑ _e ∈ K, M := Finset.sum_le_sum (fun e he => hcap e (T.latestTailChoices_legal H he))
    _ = _ := by simp [K]

end GreedyShortcuts.ChainDistance.Context
