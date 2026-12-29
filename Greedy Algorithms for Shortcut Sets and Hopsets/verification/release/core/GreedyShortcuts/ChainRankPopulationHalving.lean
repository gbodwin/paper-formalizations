import GreedyShortcuts.ChainAdmittedCone
import GreedyShortcuts.ChainRankCutReach
import GreedyShortcuts.FiniteRankAvoidanceHalving
import GreedyShortcuts.ChainPhaseBudget
import GreedyShortcuts.ChainLateEntryOutput
import GreedyShortcuts.ChainLatestTailPhase
import GreedyShortcuts.ChainCubicPotential

/-! Under a small raw gain cap, an admitted rank descent can exclude
any one earlier source. Iterating population halving bounds the length
of an important demand, with no cone-width or tie-breaking premise. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem admitted_rank_avoidance_square_bound {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (ht : (s,t) ∈ T.important) (k q : ℕ)
    (hk : 0 < k) (hSize : (T.admittedRootCone H s t).card < 2^q)
    (hLong : k < T.distance H s t)
    (hSmall : ∀ e ∈ candidates T.G, T.potential H - T.potential (insert e H) < k^3) :
    (T.distance H s t-k-1)/(3*k) < q^2 := by
  classical
  let cone := T.admittedRootCone H s t
  let vertices := cone.filter (fun v => k < T.distance H s v)
  let rank (v : V) := (T.distance H s v-k-1)/(3*k)
  let pop := T.admittedRankPopulation H s t k
  have hR : 0 < 3*k := by omega
  have hTop : t ∈ vertices := Finset.mem_filter.mpr
    ⟨T.mem_admittedRootCone.mpr ⟨ht,reachable_refl _ _⟩,hLong⟩
  have hPop : ∀ v ∈ vertices, (pop v).Nonempty := by
    intro v hv
    obtain ⟨hc,hr⟩ := Finset.mem_filter.mp hv
    exact T.admittedRankPopulation_nonempty hH hc hk hr.le
  have hAvoid : LayerAvoidance.CanAvoid vertices rank pop := by
    intro v hv hrank u hu
    obtain ⟨hc,hkV⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvi,hvt⟩ := T.mem_admittedRootCone.mp hc
    obtain ⟨hCut,_⟩ := Finset.mem_filter.mp hu
    obtain ⟨huc,huRank⟩ := Finset.mem_filter.mp hCut
    have hReach := (T.important_spec (T.mem_admittedRootCone.mp huc).1).1
    have hRoom : 3*k ≤ T.distance H s v-k-1 := by
      simpa only [Nat.one_mul] using (Nat.le_div_iff_mul_le hR).mp hrank
    have hGap : T.distance H s u+3*k < T.distance H s v := by
      rw [huRank]
      omega
    obtain ⟨p,hpi,hpr,hpv,hNot⟩ := T.exists_admitted_ancestor_avoiding_of_small_gain
      hH hReach hvi k hk (by omega) hGap hSmall
    have hpc : p ∈ cone := T.mem_admittedRootCone.mpr ⟨hpi,reachable_trans hpv hvt⟩
    refine ⟨p,Finset.mem_filter.mpr ⟨hpc,by omega⟩,?_,T.admittedRankPopulation_mono k hpv,?_⟩
    · change (T.distance H s p-k-1)/(3*k)+1 = (T.distance H s v-k-1)/(3*k)
      have he : T.distance H s p-k-1+3*k = T.distance H s v-k-1 := by omega
      rw [← he,Nat.add_div_right _ hR]
    · intro hp
      obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hp).2
      exact hNot (T.reachable_from_walk_start hH w hw w.end_mem_support)
  have hCount : vertices.card < 2^q := (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hSize
  have hPopulation : (pop t).card < 2^q :=
    (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans_lt hSize
  exact LayerAvoidance.rank_lt_square_of_small_populations
    vertices rank pop hPop hAvoid hTop hCount hPopulation

/-- A rank of at least `k+1+q²(3k)` certifies one large legal raw gain. -/
theorem gain_of_rank_population_halving {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (ht : (s,t) ∈ T.important)
    (k q : ℕ) (hk : 0 < k) (hSize : Fintype.card I < 2^q)
    (hLong : k+1+q^2*(3*k) ≤ T.distance H s t) :
    ∃ e ∈ candidates T.G, k^3 ≤ T.potential H - T.potential (insert e H) := by
  by_contra! hSmall
  have hRank := T.admitted_rank_avoidance_square_bound hH ht k q hk
    ((T.admittedRootCone_card_le_labels hH s t).trans_lt hSize) (by omega) hSmall
  have hDepth : q^2 ≤ (T.distance H s t-k-1)/(3*k) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 3*k)).mpr (by omega)
  exact hRank.not_ge hDepth

/-- This constant gives a uniform bound across states on the same
cover. The rank and population proof itself can use a smaller cone. -/
def rankPopulationFactor (m : ℕ) : ℕ := 512*(max 2 (m.log2+1))^6

/-- The common coefficient after scaling the cubic moment and the
active floor by the same positive factor. -/
def rankPopulationDecayFactor (m : ℕ) : ℕ := 512*(max 2 (m.log2+1))^4

theorem rankPopulationDecayFactor_mono : Monotone rankPopulationDecayFactor := by
  intro a b hab
  have hLog : a.log2 ≤ b.log2 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (max_le_max_left _ (Nat.add_le_add_right hLog 1)) 4)

theorem distance_cubed_le_population_factor_gain {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {s t : V} (ht : (s,t) ∈ T.important)
    (hDistance : 3 ≤ T.distance H s t) :
    ∃ e ∈ candidates T.G, (T.distance H s t)^3 ≤ rankPopulationFactor (Fintype.card I)*
      (T.potential H - T.potential (insert e H)) := by
  let m := Fintype.card I
  let q := max 2 (m.log2+1)
  let L := T.distance H s t
  have hq : 2 ≤ q := le_max_left _ _
  have hSize : m < 2^q := (Nat.lt_log2_self (n := m)).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hq2 : 4 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have hFactor : rankPopulationFactor m = 512*q^6 := rfl
  by_cases hShort : L < 4*q^2
  · obtain ⟨e,he,hGain⟩ := T.progress 2 (by decide) H (fun hs => by
      have h := hs (s,t) ht
      change T.distance H s t ≤ 2 at h
      omega)
    refine ⟨e,he,?_⟩
    change L^3 ≤ rankPopulationFactor m*(T.potential H - T.potential (insert e H))
    have hPos : 1 ≤ T.potential H - T.potential (insert e H) := by omega
    calc
      _ ≤ (4*q^2)^3 := Nat.pow_le_pow_left hShort.le 3
      _ = 64*q^6 := by ring
      _ ≤ rankPopulationFactor m*1 := by rw [hFactor,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hPos
  · let B := 4*q^2
    let k := L/B
    have hB : 0 < B := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have hk : 0 < k := by
      apply Nat.div_pos (Nat.le_of_not_gt hShort) hB
    have hLow : k*B ≤ L := Nat.div_mul_le_self _ _
    have hUpper : L < (k+1)*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self k)
    have hPart : k+1 ≤ k*q^2 := by
      have hTwo := Nat.mul_le_mul_left k (show 2 ≤ q^2 by omega)
      omega
    have hFits : k+1+q^2*(3*k) ≤ L := calc
      _ ≤ k*q^2+q^2*(3*k) := Nat.add_le_add_right hPart _
      _ = k*B := by dsimp only [B]; ring
      _ ≤ _ := hLow
    obtain ⟨e,he,hGain⟩ := T.gain_of_rank_population_halving hH ht k q hk hSize hFits
    refine ⟨e,he,?_⟩
    change L^3 ≤ rankPopulationFactor m*(T.potential H - T.potential (insert e H))
    calc
      _ ≤ ((2*k)*B)^3 := Nat.pow_le_pow_left
        (hUpper.le.trans (Nat.mul_le_mul_right B (by omega))) 3
      _ = rankPopulationFactor m*k^3 := by rw [hFactor]; dsimp only [B]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hGain

theorem population_halving_phase_budget (H : ℕ → Finset (V × V)) (L Q steps : ℕ)
    (hQ : 2 ≤ Q) (hStart : T.stopped L (H 0)) (hLegal : ∀ i < steps, H i ⊆ candidates T.G)
    (hBest : ∀ i < steps, ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hActive : ∀ i < steps, ¬ T.stopped Q (H i)) :
    steps*(Q+1)^3 ≤ rankPopulationFactor (Fintype.card I)*T.important.card*L := by
  apply T.phase_budget_of_candidate H L _ ((Q+1)^3) steps hStart hBest
  intro i hi
  have hBad := hActive i hi
  simp only [stopped,not_forall,not_le] at hBad
  obtain ⟨⟨s,t⟩,hst,hFar⟩ := hBad
  change Q < T.distance (H i) s t at hFar
  obtain ⟨e,he,hGain⟩ := T.distance_cubed_le_population_factor_gain (hLegal i hi) hst (by omega)
  exact ⟨e,he,(Nat.pow_le_pow_left (Nat.succ_le_of_lt hFar) 3).trans hGain⟩

/-- The target may be the integer half-distance or the algorithm cutoff,
whichever is larger. The original run is used at every step. -/
theorem run_phase_stopped_population_halving (D : ℕ) (hD : 2 ≤ D) (L Q start : ℕ)
    (hCut : D ≤ Q) (hStart : T.stopped L ((T.algorithm D hD).run start).1) :
    let rounds := rankPopulationFactor (Fintype.card I)*T.important.card*L/((Q+1)^3)+1
    T.stopped Q ((T.algorithm D hD).run (start+rounds)).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  let budget := rankPopulationFactor (Fintype.card I)*T.important.card*L
  let rounds := budget/((Q+1)^3)+1
  obtain ⟨hMono,hBest⟩ := T.run_segment_maximizes D Q start hD hCut
  change T.stopped Q (H rounds)
  by_contra hBad
  have hActive (i : ℕ) (hi : i < rounds) : ¬ T.stopped Q (H i) :=
    fun h => hBad (T.stopped_mono _ (hMono hi.le) h)
  have hBudget := T.population_halving_phase_budget H L Q rounds (hD.trans hCut)
    (by simpa only [H,Nat.add_zero] using hStart) (fun i _ => (A.run (start+i)).2)
    (fun i hi => hBest i (hActive i hi)) hActive
  have hTooMany := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (Q+1)^3)).mp
    (Nat.lt_succ_self (budget/((Q+1)^3)))
  exact hTooMany.not_ge hBudget

theorem trace_stopped_population_halving (D : ℕ) (hD : 2 ≤ D)
    (X : ℕ → (T.algorithm D hD).State)
    (hNext : ∀ i, T.potential (X (i+1)).1 ≤ T.potential ((T.algorithm D hD).step (X i)).1)
    (hStable : ∀ i, T.stopped D (X i).1 → T.stopped D (X (i+1)).1) :
    T.stopped D (X (2*(rankPopulationDecayFactor (Fintype.card I)*T.important.card/D^2+1))).1 := by
  classical
  let A := T.algorithm D hD
  let m := Fintype.card I
  let weight := (max 2 (m.log2+1))^2
  let C := rankPopulationDecayFactor m
  let S := T.important.card
  have hWeight : 0 < weight := Nat.pow_pos (by omega)
  have hC : C = 512*weight^2 := by dsimp [C,rankPopulationDecayFactor,weight]; ring
  have hPos : 0 < C := by rw [hC]; positivity
  have hFactor : rankPopulationFactor m = C*weight := by
    rw [hC]
    dsimp [rankPopulationFactor,weight]
    ring
  have hScale : 256*weight^2 ≤ C := by rw [hC]; omega
  let live (i : ℕ) := if A.stopped (X i).1 then 0 else A.potential (X i).1
  let P (i : ℕ) := weight*live i
  have hLive (i : ℕ) (hi : ¬ A.stopped (X i).1) : live i = A.potential (X i).1 := by simp [live,hi]
  have hBoundNext (i : ℕ) : live (i+1) ≤ A.potential (A.step (X i)).1 := by
    dsimp only [live]
    split_ifs
    · exact Nat.zero_le _
    · exact hNext i
  have hMono : Antitone P := by
    apply antitone_nat_of_succ_le
    intro i
    apply Nat.mul_le_mul_left
    by_cases hi : A.stopped (X i).1
    · have hn : A.stopped (X (i+1)).1 := hStable i hi
      simp [live,hi,hn]
    · rw [hLive i hi]
      exact (hBoundNext i).trans (A.step_potential_le (X i))
  let drop (i : ℕ) := A.potential (X i).1 - A.potential (A.step (X i)).1
  have hDrop (i : ℕ) (hi : ¬ A.stopped (X i).1) : weight*drop i ≤ P i-P (i+1) := by
    dsimp only [drop,P]
    rw [← Nat.mul_sub_left_distrib,hLive i hi]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hBoundNext i) _)
  have hCube (i : ℕ) : (P i)^3 ≤ C*S^3*(P i-P (i+1)) := by
    by_cases hi : A.stopped (X i).1
    · simp [P,live,hi]
    have hMoment : (A.potential (X i).1)^3 ≤ 256*S^3*drop i := T.step_potential_cubed D hD (X i) hi
    calc
      _ = weight^3*(A.potential (X i).1)^3 := by dsimp only [P]; rw [hLive i hi,mul_pow]
      _ ≤ weight^3*(256*S^3*drop i) := Nat.mul_le_mul_left _ hMoment
      _ = (256*weight^2)*S^3*(weight*drop i) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hScale) (hDrop i hi)
  have hFloor (i : ℕ) (hi : 0 < P i) : D^3 ≤ C*(P i-P (i+1)) := by
    have hBad : ¬ A.stopped (X i).1 := fun hs => by simp [P,live,hs] at hi
    have hRaw : D^3 ≤ rankPopulationFactor m*drop i :=
      (T.step_cubic_bounds_of_candidate D hD _ (fun H hH st hst hFar =>
        T.distance_cubed_le_population_factor_gain hH hst (by omega)) (X i) hBad).2
    rw [hFactor,mul_assoc] at hRaw
    exact hRaw.trans (Nat.mul_le_mul_left _ (hDrop i hBad))
  let rounds := 2*(C*S/D^2+1)
  have hZero : P rounds = 0 := FinitePotential.zero_after_cubic_active_floor P S D C (by omega)
    hPos hMono hCube hFloor
  change A.stopped (X rounds).1
  by_contra hBad
  have hActual : weight*A.potential (X rounds).1 = 0 := by simpa [P,hLive rounds hBad] using hZero
  have hPot := (Nat.mul_eq_zero.mp hActual).resolve_left hWeight.ne'
  have hStrict := A.step_potential_lt (X rounds) hBad
  omega

/-- Apply the sharper decay bound to the original run, allowing a phase
target that is larger than its stopping cutoff. -/
theorem run_phase_stopped_population_decay (D : ℕ) (hD : 2 ≤ D) (Q start : ℕ) (hCut : D ≤ Q) :
    let rounds := 2*(rankPopulationDecayFactor (Fintype.card I)*T.important.card/Q^2+1)
    T.stopped Q ((T.algorithm D hD).run (start+rounds)).1 := by
  let A := T.algorithm Q (hD.trans hCut)
  let B := T.algorithm D hD
  let X (i : ℕ) : A.State := ⟨(B.run (start+i)).1,(B.run (start+i)).2⟩
  obtain ⟨hMono,hBest⟩ := T.run_segment_maximizes D Q start hD hCut
  have hStable (i : ℕ) : T.stopped Q (X i).1 → T.stopped Q (X (i+1)).1 :=
    T.stopped_mono Q (hMono (Nat.le_succ i))
  have hNext (i : ℕ) : T.potential (X (i+1)).1 ≤ T.potential (A.step (X i)).1 := by
    by_cases hi : A.stopped (X i).1
    · rw [A.step_of_stopped _ hi]
      exact T.potential_antitone (hMono (Nat.le_succ i))
    · simp only [FiniteThresholdGreedy.System.step,dite_eq_left hi]
      exact hBest i hi _ (A.bestEdge (X i) hi).2.1
  exact T.trace_stopped_population_halving Q (hD.trans hCut) X hNext hStable

theorem output_card_population_halving (D : ℕ) (hD : 2 ≤ D) :
    (T.output D hD).card ≤ 2*(rankPopulationDecayFactor (Fintype.card I)*T.important.card/D^2+1) :=
  (T.algorithm D hD).final_card_of_stopped_at _
    (by
      change T.stopped D _
      simpa only [Nat.zero_add] using T.run_phase_stopped_population_decay D hD D 0 le_rfl)

end GreedyShortcuts.ChainDistance.Context
