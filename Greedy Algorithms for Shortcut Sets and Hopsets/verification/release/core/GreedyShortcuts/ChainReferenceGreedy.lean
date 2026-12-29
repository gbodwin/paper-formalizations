import GreedyShortcuts.ChainReferenceProgress
import GreedyShortcuts.FiniteThresholdGreedy
import GreedyShortcuts.FiniteCubicDecay

/-! Greedy selection, stopping, size and hop certificates for the
fixed-reference variant, with its own objective and output. -/
namespace GreedyShortcuts.ChainFixedReference

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I) (P : Priorities T)

def stopped (D : ℕ) (H : Finset (V × V)) : Prop :=
  ∀ st ∈ T.important, delta T P H st.1 st.2 ≤ D

theorem stopped_of_chain_count (D : ℕ) (hI : Fintype.card I ≤ D) (H : Finset (V × V)) :
    stopped T P D H := by
  intro st hst
  let hr := (T.important_spec hst).1
  exact (delta_le_count T P (admissible_reference T P H hr)).trans
    ((T.count_le_chains (reference T P _ _ hr)).trans hI)

theorem stopped_mono (D : ℕ) : Monotone (stopped T P D) := by
  intro H J hHJ hs st hst
  exact (delta_antitone T P st.1 st.2 hHJ).trans (hs st hst)

noncomputable def algorithm (D : ℕ) (hD : 4 ≤ D) :
    FiniteThresholdGreedy.System (V × V) where
  candidates := candidates T.G
  potential := potential T P
  stopped := stopped T P D
  stopped_mono := stopped_mono T P D
  progress H hH hbad := by
    classical
    simp only [stopped,not_forall,not_le] at hbad
    obtain ⟨st,hst,hfar⟩ := hbad
    obtain ⟨e,he,hs⟩ := cubic_drop T P hH (T.important_spec hst).1 (by omega :
      4 ≤ delta T P H st.1 st.2)
    have hp : 0 < delta T P H st.1 st.2 ^ 3 := pow_pos (by omega) 3
    exact ⟨e,he,by omega⟩

private theorem maximum_of_argmin {D : ℕ} (hD : 4 ≤ D)
    {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (hbad : ¬ stopped T P D H) (e : V × V)
    (hbest : ∀ x ∈ candidates T.G, potential T P (insert e H) ≤ potential T P (insert x H)) :
    ∃ k, D < k ∧ potential T P H ≤ T.important.card*k ∧ k^3 ≤
      128*(potential T P H - potential T P (insert e H)) := by
  classical
  have hactive := hbad
  simp only [stopped,not_forall,not_le] at hactive
  obtain ⟨st,hst,hfar⟩ := hactive
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T.important
    (fun pair => delta T P H pair.1 pair.2) ⟨st,hst⟩
  let k := delta T P H p.1 p.2
  have hk : D < k := hfar.trans_le (hmax st hst)
  refine ⟨k,hk,?_,?_⟩
  · unfold potential
    calc
      _ ≤ ∑ _st ∈ T.important,k := Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = _ := by simp
  · exact maximizing_cubic_drop T P hH (T.important_spec hp).1 (by omega : 4 ≤ k) e hbest

private theorem cubic_bounds_of_argmin {D : ℕ} (hD : 4 ≤ D)
    {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (hbad : ¬ stopped T P D H) (e : V × V)
    (hbest : ∀ x ∈ candidates T.G, potential T P (insert e H) ≤ potential T P (insert x H)) :
    let gain := potential T P H - potential T P (insert e H)
    (potential T P H)^3 ≤ 128*T.important.card^3*gain ∧ D^3 ≤ 128*gain := by
  obtain ⟨k,hk,hp,hg⟩ := maximum_of_argmin T P hD hH hbad e hbest
  dsimp only
  have hh := Nat.pow_le_pow_left hp 3
  rw [mul_pow] at hh
  exact ⟨hh.trans (by
    have h := Nat.mul_le_mul_left (T.important.card^3) hg
    simpa [mul_comm,mul_left_comm,mul_assoc] using h),
    (Nat.pow_le_pow_left hk.le 3).trans hg⟩

theorem step_maximum (D : ℕ) (hD : 4 ≤ D)
    (S : (algorithm T P D hD).State) (hbad : ¬ stopped T P D S.1) :
    ∃ k, D < k ∧ potential T P S.1 ≤ T.important.card*k ∧ k^3 ≤
      128*(potential T P S.1 - potential T P ((algorithm T P D hD).step S).1) := by
  let A := algorithm T P D hD
  have hbadA : ¬ A.stopped S.1 := hbad
  have hstep : (A.step S).1 = insert (A.bestEdge S hbadA).1 S.1 := by
    simp [FiniteThresholdGreedy.System.step,hbadA]
  change ∃ k, D < k ∧ potential T P S.1 ≤ T.important.card*k ∧
    k^3 ≤ 128*(potential T P S.1 - potential T P (A.step S).1)
  rw [hstep]
  exact maximum_of_argmin T P hD S.2 hbad _ (A.bestEdge S hbadA).2.2

theorem step_cubic_bounds (D : ℕ) (hD : 4 ≤ D)
    (S : (algorithm T P D hD).State) (hbad : ¬ stopped T P D S.1) :
    let gain := potential T P S.1 - potential T P ((algorithm T P D hD).step S).1
    (potential T P S.1)^3 ≤ 128*T.important.card^3*gain ∧ D^3 ≤ 128*gain := by
  obtain ⟨k,hk,hp,hg⟩ := step_maximum T P D hD S hbad
  dsimp only
  have hh := Nat.pow_le_pow_left hp 3
  rw [mul_pow] at hh
  exact ⟨hh.trans (by
    have h := Nat.mul_le_mul_left (T.important.card^3) hg
    simpa [mul_comm,mul_left_comm,mul_assoc] using h),
    (Nat.pow_le_pow_left hk.le 3).trans hg⟩

noncomputable def budget (D : ℕ) : ℕ := 2*(128*T.important.card/D^2+1)

theorem budget_le_of_chain_count (D : ℕ) (hD : 0 < D) (hI : Fintype.card I ≤ D^2) :
    budget T D ≤ 256*Fintype.card V+2 := by
  unfold budget
  have hnum := Nat.mul_le_mul_left 128
    (T.important_card.trans (Nat.mul_le_mul_left (Fintype.card V) hI))
  have hdiv := Nat.div_le_div_right (c := D^2) hnum
  rw [show 128*(Fintype.card V*D^2) = (128*Fintype.card V)*D^2 by ring,
    Nat.mul_div_cancel _ (pow_pos hD 2)] at hdiv
  omega

/-- A run starts empty, inserts a legal best edge at each active step, and
keeps the final edge set after stopping. Ties may depend on the full history. -/
structure ArgminTrace (D : ℕ) where
  edges : ℕ → Finset (V × V)
  empty : edges 0 = ∅
  freeze : ∀ i, stopped T P D (edges i) → edges (i+1) = edges i
  active : ∀ i, ¬ stopped T P D (edges i) →
    ∃ e ∈ candidates T.G, edges (i+1) = insert e (edges i) ∧
      ∀ x ∈ candidates T.G, potential T P (edges (i+1)) ≤ potential T P (insert x (edges i))

namespace ArgminTrace

theorem edges_le {D : ℕ} (R : ArgminTrace T P D) : Monotone R.edges := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : stopped T P D (R.edges i)
  · rw [R.freeze i h]
  · obtain ⟨e,_,he,_⟩ := R.active i h
    rw [he]
    exact subset_insert _ _

theorem legal {D : ℕ} (R : ArgminTrace T P D) (i : ℕ) :
    R.edges i ⊆ candidates T.G := by
  classical
  induction i with
  | zero => simp [R.empty]
  | succ i ih =>
    by_cases h : stopped T P D (R.edges i)
    · rwa [R.freeze i h]
    · obtain ⟨e,he,hn,_⟩ := R.active i h
      rw [hn]
      exact insert_subset he ih

theorem card_le {D : ℕ} (R : ArgminTrace T P D) (i : ℕ) :
    (R.edges i).card ≤ i := by
  classical
  induction i with
  | zero => simp [R.empty]
  | succ i ih =>
    by_cases h : stopped T P D (R.edges i)
    · rw [R.freeze i h]
      exact ih.trans (Nat.le_succ _)
    · obtain ⟨e,_,he,_⟩ := R.active i h
      rw [he]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem potential_le {D : ℕ} (R : ArgminTrace T P D) :
    Antitone (fun i => potential T P (R.edges i)) := by
  intro i j hij
  exact sum_le_sum (fun z _ => delta_antitone T P z.1 z.2 (edges_le T P R hij))

theorem step_bounds {D : ℕ} (hD : 4 ≤ D) (R : ArgminTrace T P D) (i : ℕ)
    (hbad : ¬ stopped T P D (R.edges i)) :
    let gain := potential T P (R.edges i) - potential T P (R.edges (i+1))
    (potential T P (R.edges i))^3 ≤ 128*T.important.card^3*gain ∧ D^3 ≤ 128*gain := by
  obtain ⟨e,_,he,hbest⟩ := R.active i hbad
  simpa only [he] using
    cubic_bounds_of_argmin T P hD (legal T P R i) hbad e (by simpa only [he] using hbest)

theorem card_succ_of_active {D : ℕ} (hD : 4 ≤ D) (R : ArgminTrace T P D) (i : ℕ)
    (hbad : ¬ stopped T P D (R.edges i)) : (R.edges (i+1)).card = (R.edges i).card+1 := by
  obtain ⟨e,_,he,_⟩ := R.active i hbad
  have hfresh : e ∉ R.edges i := by
    intro hm
    have hg := (step_bounds T P hD R i hbad).2
    simp [he,insert_eq_of_mem hm] at hg
    omega
  rw [he,card_insert_of_notMem hfresh]

/-- A full or partial halving phase pays from its initial potential.
Every listed pre-step distance maximum still exceeds half the phase scale. -/
theorem phase_budget {D : ℕ} (hD : 4 ≤ D) (R : ArgminTrace T P D)
    (L start steps : ℕ) (hcut : D ≤ L/2)
    (hstart : stopped T P L (R.edges start))
    (hactive : ∀ j < steps, ¬ stopped T P (L/2) (R.edges (start+j))) :
    steps*L^2 ≤ 1024*T.important.card := by
  classical
  let cost := fun j => potential T P (R.edges (start+j))
  have hpaid : ∀ j ≤ steps, j*L^3+1024*cost j ≤ 1024*cost 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hlong := hactive j (by omega)
      simp only [stopped,not_forall,not_le] at hlong
      obtain ⟨st,hst,hfar⟩ := hlong
      let k := delta T P (R.edges (start+j)) st.1 st.2
      have hfar' : L/2 < k := hfar
      have hbad : ¬ stopped T P D (R.edges (start+j)) := fun h => by
        have hk : k ≤ D := h st hst
        omega
      obtain ⟨e,_,he,hbest⟩ := R.active (start+j) hbad
      have hg : k^3 ≤ 128*(cost j-cost (j+1)) := by
        change k^3 ≤ 128*(potential T P (R.edges (start+j)) -
          potential T P (R.edges (start+(j+1))))
        rw [Nat.add_succ,he]
        exact maximizing_cubic_drop T P (legal T P R _) (T.important_spec hst).1
          (by omega : 4 ≤ k) e (by simpa only [he] using hbest)
      have hL : L ≤ 2*k := by omega
      have hv := Nat.pow_le_pow_left hL 3
      rw [mul_pow] at hv
      norm_num at hv
      have hm := potential_le T P R (show start+j ≤ start+(j+1) by omega)
      have hsub := Nat.sub_add_cancel (show cost (j+1) ≤ cost j from hm)
      have hi := ih (by omega)
      nlinarith
  have hupper : cost 0 ≤ T.important.card*L := by
    simp only [cost,Nat.add_zero,potential]
    calc
      _ ≤ ∑ _st ∈ T.important,L := Finset.sum_le_sum (fun st hst => hstart st hst)
      _ = _ := by simp
  have h := hpaid steps le_rfl
  have hm : (steps*L^2)*L ≤ (1024*T.important.card)*L := by nlinarith
  exact Nat.le_of_mul_le_mul_right hm (by omega : 0 < L)

private noncomputable def live {D : ℕ} (R : ArgminTrace T P D) (i : ℕ) : ℕ := by
  classical
  exact if stopped T P D (R.edges i) then 0 else potential T P (R.edges i)

private theorem live_le {D : ℕ} (R : ArgminTrace T P D) (i : ℕ) :
    live T P R i ≤ potential T P (R.edges i) := by
  classical
  unfold live
  split <;> simp

private theorem live_antitone {D : ℕ} (R : ArgminTrace T P D) :
    Antitone (live T P R) := by
  classical
  intro i j hij
  by_cases hs : stopped T P D (R.edges i)
  · have hj := stopped_mono T P D (edges_le T P R hij) hs
    simp [live,hs,hj]
  · simpa only [live,ite_eq_right hs] using
      (live_le T P R j).trans (potential_le T P R hij)

theorem stopped_after_budget {D : ℕ} (hD : 4 ≤ D) (R : ArgminTrace T P D) :
    stopped T P D (R.edges (budget T D)) := by
  classical
  have hcube : ∀ i,(live T P R i)^3 ≤ 128*T.important.card^3*
      (live T P R i-live T P R (i+1)) := by
    intro i
    by_cases hs : stopped T P D (R.edges i)
    · simp [live,hs]
    · have hi : live T P R i = potential T P (R.edges i) := by simp [live,hs]
      rw [hi]
      exact (step_bounds T P hD R i hs).1.trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (live_le T P R (i+1)) _))
  have hfloor : ∀ i,0 < live T P R i → D^3 ≤ 128*(live T P R i-live T P R (i+1)) := by
    intro i hp
    have hs : ¬ stopped T P D (R.edges i) := fun h => by simp [live,h] at hp
    have hi : live T P R i = potential T P (R.edges i) := by simp [live,hs]
    rw [hi]
    exact (step_bounds T P hD R i hs).2.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (live_le T P R (i+1)) _))
  have hz : live T P R (budget T D) = 0 :=
    FinitePotential.zero_after_cubic_active_floor (live T P R) T.important.card D 128 (by omega) (by decide)
      (live_antitone T P R) hcube hfloor
  by_contra hs
  have hg := (step_bounds T P hD R (budget T D) hs).2
  simp [live,hs] at hz
  rw [hz] at hg
  have hpos : 0 < D^3 := pow_pos (by omega) 3
  simp at hg
  omega

theorem stable {D : ℕ} (R : ArgminTrace T P D)
    (k : ℕ) (hk : stopped T P D (R.edges k)) (j : ℕ) : R.edges (k+j) = R.edges k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,R.freeze _ (stopped_mono T P D (edges_le T P R (by omega)) hk),ih]

theorem card_le_budget {D : ℕ} (hD : 4 ≤ D) (R : ArgminTrace T P D)
    (i : ℕ) : (R.edges i).card ≤ budget T D := by
  by_cases hi : i ≤ budget T D
  · exact (card_le T P R i).trans hi
  · have hEq := stable T P R (budget T D) (stopped_after_budget T P hD R) (i-budget T D)
    rw [Nat.add_sub_of_le (by omega : budget T D ≤ i)] at hEq
    exact (congrArg Finset.card hEq).le.trans (card_le T P R (budget T D))

theorem output_bounds {D U : ℕ} (hD : 4 ≤ D) (hcover : IsCover T U)
    (R : ArgminTrace T P D) (i : ℕ) (hstop : stopped T P D (R.edges i)) :
    (T.base ∪ R.edges i) ⊆ candidates T.G ∧
    (T.base ∪ R.edges i).card ≤ T.K*Fintype.card V + budget T D ∧
    ∀ s t, Reachable T.G s t → ∃ q : DWalk s t,
      Allowed (augment T.G (T.base ∪ R.edges i)) q ∧ q.length ≤ 5*D+2*U+4 := by
  have hlegal := legal T P R i
  refine ⟨T.augmentation_legal hlegal,?_,?_⟩
  · apply (card_union_le _ _).trans
    exact Nat.add_le_add (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
      (card_le_budget T P hD R i)
  · intro s t hr
    have hUnrestricted : T.stopped D (R.edges i) := fun z hz =>
      (unrestricted_le_delta T P (T.important_spec hz).1).trans (hstop z hz)
    obtain ⟨q,hq,hlen⟩ := T.stopped_hop_bound hcover hlegal hUnrestricted hr
    exact ⟨q,hq,by omega⟩

end ArgminTrace

/-- The concrete Lean run is one member of the relation. -/
noncomputable def canonicalTrace {D : ℕ} (hD : 4 ≤ D) : ArgminTrace T P D := by
  classical
  let A := algorithm T P D hD
  refine ⟨fun i => (A.run i).1,rfl,?_,?_⟩
  · intro i hi
    rw [FiniteThresholdGreedy.System.run_succ,A.step_of_stopped (A.run i) hi]
  · intro i hbad
    have hi : ¬ A.stopped (A.run i).1 := hbad
    let e := A.bestEdge (A.run i) hi
    have he : (A.run (i+1)).1 = insert e.1 (A.run i).1 := by
      simp [FiniteThresholdGreedy.System.step,hi,e]
    refine ⟨e.1,e.2.1,he,?_⟩
    rw [he]
    exact e.2.2

theorem phase_budget (D : ℕ) (hD : 4 ≤ D) (L start steps : ℕ) (hcut : D ≤ L/2)
    (hstart : stopped T P L ((algorithm T P D hD).run start).1)
    (hactive : ∀ j < steps, ¬ stopped T P (L/2) ((algorithm T P D hD).run (start+j)).1) :
    steps*L^2 ≤ 1024*T.important.card :=
  ArgminTrace.phase_budget T P hD (canonicalTrace T P hD) L start steps hcut hstart hactive

theorem stopped_after_budget (D : ℕ) (hD : 4 ≤ D) :
    stopped T P D ((algorithm T P D hD).run (2*(128*T.important.card/D^2+1))).1 :=
  ArgminTrace.stopped_after_budget T P hD (canonicalTrace T P hD)

noncomputable def output (D : ℕ) (hD : 4 ≤ D) : Finset (V × V) :=
  let A := algorithm T P D hD
  (A.run A.candidates.card).1

theorem output_card (D : ℕ) (hD : 4 ≤ D) :
    (output T P D hD).card ≤ 2*(128*T.important.card/D^2+1) :=
  (algorithm T P D hD).final_card_of_stopped_at _ (stopped_after_budget T P D hD)

noncomputable def shortcuts (D : ℕ) (hD : 4 ≤ D) : Finset (V × V) :=
  T.base ∪ output T P D hD

theorem shortcuts_legal (D : ℕ) (hD : 4 ≤ D) :
    shortcuts T P D hD ⊆ candidates T.G :=
  T.augmentation_legal ((algorithm T P D hD).run _).2

theorem shortcuts_card (D : ℕ) (hD : 4 ≤ D) :
    (shortcuts T P D hD).card ≤ T.K*Fintype.card V +
      2*(128*(Fintype.card V*Fintype.card I)/D^2+1) := by
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
    ((output_card T P D hD).trans (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 128 T.important_card)) 1)))

theorem shortcuts_hop_bound {U : ℕ} (hcover : IsCover T U)
    (D : ℕ) (hD : 4 ≤ D) {s t : V} (hr : Reachable T.G s t) :
    ∃ q : DWalk s t, Allowed (augment T.G (shortcuts T P D hD)) q ∧ q.length ≤ 5*D+2*U+4 := by
  let A := algorithm T P D hD
  have hstop : stopped T P D (output T P D hD) := A.run_terminates
  have hlegal : output T P D hD ⊆ candidates T.G := (A.run _).2
  have hold : T.stopped D (output T P D hD) := by
    intro st hst
    exact (unrestricted_le_delta T P (T.important_spec hst).1).trans (hstop st hst)
  obtain ⟨q,hq,hlen⟩ := T.stopped_hop_bound hcover hlegal hold hr
  exact ⟨q,hq,by omega⟩

end GreedyShortcuts.ChainFixedReference
