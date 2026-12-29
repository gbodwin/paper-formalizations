import GreedyShortcuts.GeneralPowerBound
import GreedyShortcuts.RawKernelSamples
import GreedyShortcuts.RawSCCGreedy

/-! The Section 3.3 preprocessing and Algorithm 1 from Boolean adjacency
in every target regime. Both the SCC and the sampled-kernel branches run
the executable greedy on their computed condensation. -/
namespace GreedyShortcuts.RawGeneralGreedy

open DirectedPaths KernelSamplingBalance
open RawGraphGreedy (Graph)

variable {n : ℕ}

def kernelOutput (edge : Fin n → Fin n → Bool) (b : ℕ) : Finset (Fin n × Fin n) :=
  let D := RawKernelSamples.build edge (radius n b)
  D.model.mapShortcuts (RawSCCGreedy.output D.adjacency b)

theorem kernelOutput_legal (edge : Fin n → Fin n → Bool) (b : ℕ) (hb : 1 ≤ b) :
    kernelOutput edge b ⊆ candidates (Graph edge) := by
  let D := RawKernelSamples.build edge (radius n b)
  have hJ := RawSCCGreedy.output_legal D.adjacency b hb
  change _ ⊆ candidates (fun a c => D.adjacency a c = true) at hJ
  rw [D.graph_eq] at hJ
  exact D.model.map_legal hJ

theorem kernelOutput_card (edge : Fin n → Fin n → Bool) (b : ℕ) (hb : 8 ≤ b)
    (hk : 2*logarithm n ≤ b^3) :
    (kernelOutput edge b).card ≤ (Nat.log 2 (b^9)+1)*(131074*b^3+1) := by
  let D := RawKernelSamples.build edge (radius n b)
  have hD : D.count ≤ b^3 := D.count_le.trans (sample_budget n b (by omega) hk)
  have hl : Nat.log 2 (D.count^3)+1 ≤ Nat.log 2 (b^9)+1 := by
    apply Nat.add_le_add_right
    apply Nat.log_mono_right
    simpa only [← pow_mul] using Nat.pow_le_pow_left hD 3
  refine (D.model.map_card _).trans ((RawSCCGreedy.output_card_kernel D.adjacency b hb hD).trans ?_)
  exact Nat.mul_le_mul hl (by omega)

theorem kernelOutput_hop (edge : Fin n → Fin n → Bool) (b B : ℕ) (hb : 1 ≤ b)
    (hreg : b^3 ≤ logarithm n*n) (hB : 42*logarithm n*n ≤ B*b^2) {s t : Fin n}
    (hs : Reachable (Graph edge) s t) : hopDist (augment (Graph edge) (kernelOutput edge b)) s t ≤ B := by
  let r := radius n b
  let D := RawKernelSamples.build edge r
  let J := RawSCCGreedy.output D.adjacency b
  have hJ : ∀ u v, Reachable (fun a c => D.adjacency a c = true) u v →
      hopDist (augment (fun a c => D.adjacency a c = true) J) u v ≤ 3*b+2 :=
    fun _ _ => RawSCCGreedy.output_hop_bound D.adjacency b hb
  rw [D.graph_eq] at hJ
  have hh := D.model.map_hop_bound J (3*b+2) (by omega) hJ hs
  change hopDist (augment (Graph edge) (kernelOutput edge b)) s t ≤ 2*(2*r)+(2*r+2)*(3*b+2) at hh
  have h := hh.trans (show 2*(2*r)+(2*r+2)*(3*b+2) ≤ 7*(2*r+2)*b by
    have hmul := Nat.mul_le_mul_left (4*(2*r+2)) hb
    nlinarith)
  have hscale : (2*r+2)*b^3 ≤ 6*logarithm n*n := scale n b hreg
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < b^2)
  calc
    _ ≤ (7*(2*r+2)*b)*b^2 := Nat.mul_le_mul_right _ h
    _ = 7*((2*r+2)*b^3) := by ring
    _ ≤ 7*(6*logarithm n*n) := Nat.mul_le_mul_left _ hscale
    _ = 42*logarithm n*n := by ring
    _ ≤ _ := hB

def output (edge : Fin n → Fin n → Bool) (B : ℕ) : Finset (Fin n × Fin n) :=
  let b := parameter n B
  if n ≤ B then ∅ else if 5 ≤ B then
    if b^3 ≤ logarithm n*n then kernelOutput edge b else RawSCCGreedy.output edge ((B-2)/3)
  else RawGraphGreedy.output edge B

theorem output_empty_of_le_target (edge : Fin n → Fin n → Bool) (B : ℕ) (hn : n ≤ B) :
    output edge B = ∅ := by simp [output, hn]

theorem output_legal (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 1 ≤ B) :
    output edge B ⊆ candidates (Graph edge) := by
  unfold output
  dsimp only
  split_ifs with _ h5
  · exact Finset.empty_subset _
  · exact kernelOutput_legal edge _ ((by decide : 1 ≤ 8).trans (parameter_ge n B))
  · exact RawSCCGreedy.output_legal edge _ (by omega)
  · exact RawGraphGreedy.output_legal edge B hB

theorem output_reachable_iff (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 1 ≤ B) (s t : Fin n) :
    Reachable (augment (Graph edge) (output edge B)) s t ↔ Reachable (Graph edge) s t :=
  reachable_augment_iff _ _ (output_legal edge B hB) s t

theorem output_hop_bound (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 1 ≤ B) {s t : Fin n}
    (hs : Reachable (Graph edge) s t) : hopDist (augment (Graph edge) (output edge B)) s t ≤ B := by
  unfold output
  dsimp only
  split_ifs with hn h5 hk
  · have he : augment (Graph edge) (∅ : Finset (Fin n × Fin n)) = Graph edge := by
      funext u v
      simp [augment]
    rw [he]
    exact (hopDist_lt_card (Graph edge) hs).le.trans (by simpa only [Fintype.card_fin] using hn)
  · exact kernelOutput_hop edge _ B ((by decide : 1 ≤ 8).trans (parameter_ge n B)) hk
      (parameter_target n B (by omega)) hs
  · exact RawSCCGreedy.target_hop_bound edge B h5 hs
  · exact RawGraphGreedy.output_hop_bound edge B hB hs

theorem output_card (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 1 ≤ B) :
    (output edge B).card ≤ GeneralDirected.bound n B := by
  let b := parameter n B
  have hquad : (output edge B).card ≤ n^2 := by
    simpa only [Fintype.card_fin] using
      (Finset.card_le_card (output_legal edge B hB)).trans (GraphGreedy.candidates_card_le (Graph edge))
  by_cases hn : n ≤ B
  · rw [output_empty_of_le_target edge B hn, Finset.card_empty]
    exact Nat.zero_le _
  by_cases h5 : 5 ≤ B
  · by_cases hk : b^3 ≤ logarithm n*n
    · have he : output edge B = kernelOutput edge b := by
        have hk' : (parameter n B)^3 ≤ logarithm n*n := hk
        simp only [output, ite_eq_right hn, ite_eq_left h5, ite_eq_left hk', b]
      rw [he]
      have h := kernelOutput_card edge b (parameter_ge n B) (parameter_budget n B)
      have ht : (kernelOutput edge b).card ≤ GeneralDirected.kernelTerm n B :=
        h.trans (Nat.mul_le_mul_left _ (by have := GeneralDirected.parameter_cube n B; change b^3 ≤ _ at this; omega))
      exact ht.trans (by unfold GeneralDirected.bound; omega)
    · have hlarge : logarithm n*n < (parameter n B)^3 := Nat.lt_of_not_ge hk
      rcases KernelRegimes.parameter_large_split n B hlarge with hsmall | hscale
      · have hpow : n^2 ≤ 1000000*(logarithm n)^4 := by
          simpa [← pow_mul, mul_pow] using Nat.pow_le_pow_left hsmall 2
        exact hquad.trans (hpow.trans (by unfold GeneralDirected.bound; omega))
      · have he : output edge B = RawSCCGreedy.output edge ((B-2)/3) := by
          have hk' : ¬ (parameter n B)^3 ≤ logarithm n*n := hk
          simp only [output, ite_eq_right hn, ite_eq_left h5, ite_eq_right hk']
        rw [he]
        have hc := SCCGeneral.retarget_card n B _ h5 (RawSCCGreedy.output_card_any edge _ (by omega))
        exact (GeneralDirected.scc_absorb_bound n B _ h5 hscale hc).trans (by unfold GeneralDirected.bound; omega)
  · exact hquad.trans ((GeneralDirected.tiny_target_bound n B hB (by omega)).trans (by unfold GeneralDirected.bound; omega))

/-- The general-directed size guarantee of Theorem 1.4 for the literal
computed output, with all finite rounding and regime choices internal. -/
theorem output_card_log (edge : Fin n → Fin n → Bool) (B : ℕ) (hB : 1 ≤ B) (hn : 2 ≤ n) :
    ((output edge B).card:ℝ) ≤ 1152000000000000000*(Real.logb 2 (n:ℝ))^4*
      ((n:ℝ)^(3/(2:ℝ))/(B:ℝ)^(3/(2:ℝ))+(n:ℝ)^2/(B:ℝ)^3) := by
  apply GeneralPowerBound.card_log_of_bound n B _ hB hn (output_card edge B hB)
  intro h
  rw [output_empty_of_le_target edge B h, Finset.card_empty]

end GreedyShortcuts.RawGeneralGreedy
