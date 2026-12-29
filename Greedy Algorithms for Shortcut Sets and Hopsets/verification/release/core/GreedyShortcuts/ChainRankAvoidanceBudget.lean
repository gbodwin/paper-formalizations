import GreedyShortcuts.ChainRankAvoidance
import GreedyShortcuts.ChainProjectedConeOwners
import GreedyShortcuts.FiniteRankAvoidance
import GreedyShortcuts.BinomialAvoidanceEntropy

/-! In one actual root cone, uniformly short rebased demands force
binomially many ways of avoiding the cut's original sources. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The reachable root entries on one exact normalized rank in a target cone. -/
noncomputable def rootRankCut (H : Finset (V × V)) (s t : V) (i : ℕ) : Finset V := by
  classical
  exact (T.rootHeadCone s t).filter (fun u => T.distance H s u = i)

/-- Sources on the fixed cut that can reach a particular later entry. -/
noncomputable def rootRankPopulation (H : Finset (V × V)) (s t : V) (i : ℕ) (v : V) : Finset V := by
  classical
  exact (T.rootRankCut H s t i).filter (fun u => Reachable T.G u v)

theorem rootRankPopulation_mono {H : Finset (V × V)} {s t v w : V} (i : ℕ)
    (hwv : Reachable T.G w v) :
    T.rootRankPopulation H s t i w ⊆ T.rootRankPopulation H s t i v := by
  classical
  intro u hu
  obtain ⟨hcut,hreach⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hcut,reachable_trans hreach hwv⟩

theorem rootRankPopulation_nonempty {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t v : V} (hv : v ∈ T.rootHeadCone s t) {i : ℕ} (hi : 0 < i)
    (hiv : i ≤ T.distance H s v) :
    (T.rootRankPopulation H s t i v).Nonempty := by
  classical
  obtain ⟨hip,hvt,_⟩ := T.mem_rootHeadCone_iff.mp hv
  obtain ⟨u,hu,hlevel,huv⟩ := T.rank_cut_entry_ancestor hH (T.important_spec hip).1 hi hiv
  have hc := T.mem_rootHeadCone_iff.mpr ⟨hu,reachable_trans huv hvt,T.important_covered hu⟩
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc,hlevel⟩,huv⟩⟩

theorem rootRankPopulation_target (H : Finset (V × V)) (s t : V) (i : ℕ) :
    T.rootRankPopulation H s t i t = T.rootRankCut H s t i := by
  classical
  apply Finset.filter_eq_self.mpr
  intro u hu
  exact (T.mem_rootHeadCone_iff.mp (Finset.mem_filter.mp hu).1).2.1

theorem rootRankCut_mono_target {H : Finset (V × V)} {s v t : V} (i : ℕ)
    (hvt : Reachable T.G v t) : T.rootRankCut H s v i ⊆ T.rootRankCut H s t i := by
  classical
  exact Finset.filter_subset_filter _ (T.rootHeadCone_mono hvt)

/-- Different exact root ranks use disjoint portions of the fixed cone. -/
theorem rootRankCuts_card_sum_le (H : Finset (V × V)) (s t : V) (ranks : Finset ℕ) :
    (∑ i ∈ ranks, (T.rootRankCut H s t i).card) ≤ (T.rootHeadCone s t).card := by
  classical
  have hd : (ranks : Set ℕ).PairwiseDisjoint (T.rootRankCut H s t) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  exact (Finset.mem_filter.mp hi).1

/-- Rank avoidance can omit a fixed set of source rows if every target in
the strip still has some remaining source on the cut. -/
theorem root_rank_binomial_bound_of_avoidance_omitting {H : Finset (V × V)}
    {s t : V} (ht : (s,t) ∈ T.important) (i base R q : ℕ)
    (hR : 0 < R) (hbase : base < T.distance H s t)
    (hq : q ≤ (T.distance H s t - base - 1) / R)
    (blocked : Finset V)
    (hpop : ∀ v ∈ T.rootHeadCone s t, base < T.distance H s v →
      T.distance H s v ≤ T.distance H s t → (T.rootRankPopulation H s t i v \ blocked).Nonempty)
    (havoid : ∀ u ∈ T.rootRankCut H s t i \ blocked, ∀ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v → T.distance H s v ≤ T.distance H s t →
      ∃ p, (s,p) ∈ T.important ∧ T.distance H s p = T.distance H s v - R ∧
        Reachable T.G p v ∧ ¬ Reachable T.G u p) :
    (T.distance H s t - base - 1) / R + 1 ≤ (T.rootRankCut H s t i \ blocked).card ∧
      (T.rootRankCut H s t i \ blocked).card.choose q ≤
        (T.rootHeadCone s t).card *
          ((T.rootRankCut H s t i \ blocked).card -
            ((T.distance H s t - base - 1) / R - q + 1)).choose q := by
  classical
  let cone := T.rootHeadCone s t
  let W := cone.filter (fun v => base < T.distance H s v ∧
    T.distance H s v ≤ T.distance H s t)
  let rank (v : V) := (T.distance H s v - base - 1) / R
  let pop (v : V) := T.rootRankPopulation H s t i v \ blocked
  have htc : t ∈ cone := T.mem_rootHeadCone_iff.mpr
    ⟨ht,reachable_refl _ _,T.important_covered ht⟩
  have htW : t ∈ W := Finset.mem_filter.mpr ⟨htc,hbase,le_rfl⟩
  have hnonempty : ∀ v ∈ W, (pop v).Nonempty := by
    intro v hv
    obtain ⟨hc,hl,hu⟩ := Finset.mem_filter.mp hv
    exact hpop v hc hl hu
  have hav : LayerAvoidance.CanAvoid W rank pop := by
    intro v hv hr u hu
    obtain ⟨hvc,hvlo,hvhi⟩ := Finset.mem_filter.mp hv
    obtain ⟨humem,hub⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hcut,_⟩ := Finset.mem_filter.mp humem
    have hvt := (T.mem_rootHeadCone_iff.mp hvc).2.1
    have hdr : R ≤ T.distance H s v - base - 1 := by
      have hh : 1 ≤ (T.distance H s v - base - 1) / R := hr
      simpa only [Nat.one_mul] using (Nat.le_div_iff_mul_le hR).mp hh
    have hstrict : base + R < T.distance H s v := by omega
    obtain ⟨p,hpi,hpd,hpv,hno⟩ :=
      havoid u (Finset.mem_sdiff.mpr ⟨hcut,hub⟩) v hvc hstrict hvhi
    have hpc : p ∈ cone := T.mem_rootHeadCone_iff.mpr
      ⟨hpi,reachable_trans hpv hvt,T.important_covered hpi⟩
    have hpW : p ∈ W := Finset.mem_filter.mpr ⟨hpc,by omega,by omega⟩
    have hpvRank : T.distance H s p - base - 1 + R = T.distance H s v - base - 1 := by omega
    refine ⟨p,hpW,?_,Finset.sdiff_subset_sdiff_left blocked (T.rootRankPopulation_mono i hpv),?_⟩
    · change (T.distance H s p - base - 1) / R + 1 =
        (T.distance H s v - base - 1) / R
      rw [← hpvRank, Nat.add_div_right _ hR]
    · exact fun hm => hno (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
  rw [← T.rootRankPopulation_target]
  exact ⟨LayerAvoidance.population_card_lower W rank pop hnonempty hav htW,
    (LayerAvoidance.avoidance_binomial_bound W rank pop hnonempty hav htW hq).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _)))⟩

/-- A short rebased demand supplies the avoidance witness for each
remaining source and target in the strip. -/
theorem root_rank_binomial_bound_omitting {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (ht : (s,t) ∈ T.important) (i base R q : ℕ)
    (hibase : i ≤ base) (hR : 0 < R) (hbase : base < T.distance H s t)
    (hq : q ≤ (T.distance H s t - base - 1) / R)
    (blocked : Finset V)
    (hpop : ∀ v ∈ T.rootHeadCone s t, base < T.distance H s v →
      T.distance H s v ≤ T.distance H s t → (T.rootRankPopulation H s t i v \ blocked).Nonempty)
    (hshort : ∀ u ∈ T.rootRankCut H s t i \ blocked, ∀ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v → T.distance H s v ≤ T.distance H s t →
      (u,v) ∈ T.important → T.distance H u v ≤ R) :
    (T.distance H s t - base - 1) / R + 1 ≤ (T.rootRankCut H s t i \ blocked).card ∧
      (T.rootRankCut H s t i \ blocked).card.choose q ≤
        (T.rootHeadCone s t).card *
          ((T.rootRankCut H s t i \ blocked).card -
            ((T.distance H s t - base - 1) / R - q + 1)).choose q := by
  apply T.root_rank_binomial_bound_of_avoidance_omitting ht i base R q hR hbase hq blocked hpop
  intro u hu v hv hlo hhi
  obtain ⟨huc,hui⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1
  have hsu := (T.important_spec (T.mem_rootHeadCone_iff.mp huc).1).1
  have hvi := (T.mem_rootHeadCone_iff.mp hv).1
  exact T.rank_cut_exists_avoidance_of_important hH hsu hvi R (by omega)
    (hshort u hu v hv hlo hhi)

theorem rootRankPopulation_eq_cut {H : Finset (V × V)} {s t v : V} (i : ℕ)
    (hvt : Reachable T.G v t) : T.rootRankPopulation H s t i v = T.rootRankCut H s v i := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hcut,huv⟩ := Finset.mem_filter.mp hu
    obtain ⟨hucone,hur⟩ := Finset.mem_filter.mp hcut
    obtain ⟨hui,_,huc⟩ := T.mem_rootHeadCone_iff.mp hucone
    exact Finset.mem_filter.mpr ⟨T.mem_rootHeadCone_iff.mpr ⟨hui,huv,huc⟩,hur⟩
  · intro hu
    have huv := (T.mem_rootHeadCone_iff.mp (Finset.mem_filter.mp hu).1).2.1
    exact Finset.mem_filter.mpr ⟨T.rootRankCut_mono_target i hvt hu,huv⟩

/-- Only the source rank and target strip are assumed short. No geometry
or maximum-degree premise on the original graph is required. -/
theorem root_rank_binomial_bound {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (ht : (s,t) ∈ T.important) (i base R q : ℕ)
    (hi : 0 < i) (hibase : i ≤ base) (hR : 0 < R) (hbase : base < T.distance H s t)
    (hq : q ≤ (T.distance H s t - base - 1) / R)
    (hshort : ∀ u ∈ T.rootRankCut H s t i, ∀ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v → T.distance H s v ≤ T.distance H s t →
      (u,v) ∈ T.important → T.distance H u v ≤ R) :
    (T.distance H s t - base - 1) / R + 1 ≤ (T.rootRankCut H s t i).card ∧
      (T.rootRankCut H s t i).card.choose q ≤
        (T.rootHeadCone s t).card *
          ((T.rootRankCut H s t i).card -
            ((T.distance H s t - base - 1) / R - q + 1)).choose q := by
  have hpop (v : V) (hv : v ∈ T.rootHeadCone s t) (hl : base < T.distance H s v)
      (_ : T.distance H s v ≤ T.distance H s t) :
      (T.rootRankPopulation H s t i v \ (∅ : Finset V)).Nonempty := by
    rw [Finset.sdiff_empty]
    exact T.rootRankPopulation_nonempty hH hv hi (hibase.trans hl.le)
  have short := T.root_rank_binomial_bound_omitting hH ht i base R q hibase hR hbase hq ∅ hpop
  simpa only [Finset.sdiff_empty] using short (by simpa only [Finset.sdiff_empty] using hshort)

/-- The same finite count gives an explicit logarithmic constraint on
every root-rank cut with uniformly short rebased rows into the strip. -/
theorem root_rank_logarithmic_bound {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (ht : (s,t) ∈ T.important) (i base R q : ℕ)
    (hi : 0 < i) (hibase : i ≤ base) (hR : 0 < R) (hbase : base < T.distance H s t)
    (hq0 : 0 < q) (hq : q ≤ (T.distance H s t - base - 1) / R)
    (hshort : ∀ u ∈ T.rootRankCut H s t i, ∀ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v → T.distance H s v ≤ T.distance H s t →
      (u,v) ∈ T.important → T.distance H u v ≤ R) :
    ((↑((T.distance H s t - base - 1) / R - q + 1) : ℝ) * q) /
      (T.rootRankCut H s t i).card ≤ Real.log (T.rootHeadCone s t).card := by
  obtain ⟨hpop,hbin⟩ := T.root_rank_binomial_bound hH ht i base R q
    hi hibase hR hbase hq hshort
  exact LayerAvoidance.log_lower_of_binomial_bound
    ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans hpop) hq0
    ((hq.trans (Nat.le_succ _)).trans hpop) hbin

/-- A cut and a target strip violating the logarithmic constraint
contain an actual important demand with distance strictly above R. -/
theorem root_rank_exists_long_of_log_violation {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (ht : (s,t) ∈ T.important) (i base R q : ℕ)
    (hi : 0 < i) (hibase : i ≤ base) (hR : 0 < R) (hbase : base < T.distance H s t)
    (hq0 : 0 < q) (hq : q ≤ (T.distance H s t - base - 1) / R)
    (hvio : Real.log (T.rootHeadCone s t).card <
      ((↑((T.distance H s t - base - 1) / R - q + 1) : ℝ) * q) /
        (T.rootRankCut H s t i).card) :
    ∃ u ∈ T.rootRankCut H s t i, ∃ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v ∧ T.distance H s v ≤ T.distance H s t ∧
      (u,v) ∈ T.important ∧ R < T.distance H u v := by
  classical
  by_contra hn
  apply (not_le_of_gt hvio)
  apply T.root_rank_logarithmic_bound hH ht i base R q hi hibase hR hbase hq0 hq
  intro u hu v hv hlo hhi himp
  exact Nat.le_of_not_gt (fun h => hn ⟨u,hu,v,hv,hlo,hhi,himp,h⟩)

/-- A nonnegative logarithmic test transfers to an ancestor's cone
as soon as its rank cut is nonempty. -/
theorem root_rank_log_violation_in_ancestor_cone {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t p : V} (hp : (s,p) ∈ T.important) (hpt : Reachable T.G p t)
    (i : ℕ) (hi : 0 < i) (hip : i ≤ T.distance H s p) (numerator : ℝ) (hn : 0 ≤ numerator)
    (hvio : Real.log (T.rootHeadCone s t).card < numerator / (T.rootRankCut H s t i).card) :
    Real.log (T.rootHeadCone s p).card < numerator / (T.rootRankCut H s p i).card := by
  have hpcone : p ∈ T.rootHeadCone s p :=
    T.mem_rootHeadCone_iff.mpr ⟨hp,reachable_refl _ _,T.important_covered hp⟩
  have hcone : T.rootHeadCone s p ⊆ T.rootHeadCone s t := T.rootHeadCone_mono hpt
  have hcut : T.rootRankCut H s p i ⊆ T.rootRankCut H s t i := T.rootRankCut_mono_target i hpt
  have hN : (0 : ℝ) < (T.rootHeadCone s p).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨p,hpcone⟩
  have hNle : (↑(T.rootHeadCone s p).card : ℝ) ≤ (T.rootHeadCone s t).card := by
    exact_mod_cast (Finset.card_le_card hcone)
  have hwNat := T.rootRankPopulation_nonempty hH hpcone hi
    hip
  rw [T.rootRankPopulation_target] at hwNat
  have hw : (0 : ℝ) < (T.rootRankCut H s p i).card := by
    exact_mod_cast Finset.card_pos.mpr hwNat
  have hwle : (↑(T.rootRankCut H s p i).card : ℝ) ≤ (T.rootRankCut H s t i).card := by
    exact_mod_cast (Finset.card_le_card hcut)
  exact (Real.log_le_log hN hNle).trans_lt
    (hvio.trans_le (div_le_div_of_nonneg_left hn hw hwle))

/-- The width and total cone size can both be measured in the larger
target cone when searching for a long row in any chosen rank strip. -/
theorem root_strip_exists_long_of_log_violation {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (ht : (s,t) ∈ T.important)
    (i base top R q : ℕ) (hi : 0 < i) (hibase : i ≤ base) (hR : 0 < R)
    (hbase : base < top) (htop : top ≤ T.distance H s t)
    (hq0 : 0 < q) (hq : q ≤ (top - base - 1) / R)
    (hvio : Real.log (T.rootHeadCone s t).card <
      ((↑((top - base - 1) / R - q + 1) : ℝ) * q) /
        (T.rootRankCut H s t i).card) :
    ∃ u ∈ T.rootRankCut H s t i, ∃ v ∈ T.rootHeadCone s t,
      base + R < T.distance H s v ∧ T.distance H s v ≤ top ∧
      (u,v) ∈ T.important ∧ R < T.distance H u v := by
  obtain ⟨p,hp,hpr,hpt⟩ := T.rank_cut_entry_ancestor hH (T.important_spec ht).1
    (Nat.zero_lt_of_lt hbase) htop
  have hcone : T.rootHeadCone s p ⊆ T.rootHeadCone s t := T.rootHeadCone_mono hpt
  have hcut : T.rootRankCut H s p i ⊆ T.rootRankCut H s t i := T.rootRankCut_mono_target i hpt
  have hsmall := T.root_rank_log_violation_in_ancestor_cone hH hp hpt i hi
    (by omega) _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hvio
  rw [← hpr] at hsmall
  obtain ⟨u,hu,v,hv,hlo,hhi,him,hd⟩ := T.root_rank_exists_long_of_log_violation hH hp
    i base R q hi hibase hR (hpr ▸ hbase) hq0 (hpr ▸ hq) hsmall
  exact ⟨u,hcut hu,v,hcone hv,hlo,hhi.trans_eq hpr,him,hd⟩

end GreedyShortcuts.ChainDistance.Context
