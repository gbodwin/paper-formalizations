import OccDriver

namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform Algorithmic.Arithmetic
variable {V : Type} {n : ℕ} [Fintype V] {q : Table V → Cut V} {κ : ℕ}

/-- A signed cut oracle on rational inputs only. -/
def OracleOK (q : Table V → Cut V) (κ : ℕ) :=
  ∀ D C, (readCut D C).1 ≤ (κ:ℚ) * (readCut D (q D)).1

theorem bridge (hk : 0 < κ) (hq : OracleOK q κ) :
    ∃ Q : Mat V → Cut V, (∀ D, q D = Q (RefineRun.lift D)) ∧ Oracle.Guarantee Q κ := by
  obtain ⟨Q,h,rat⟩ := rational_oracle q κ hq
  obtain ⟨Q',eq,good⟩ := Algorithmic.Arithmetic.extend hk rat
  exact ⟨Q',fun D => (h D).trans (eq _ ((table_iff _).mpr ⟨D,rfl⟩)),good⟩

variable [Nonempty V] (e : V ≃ Fin n) (U : ℕ)
variable {A : Table V} {G : Graph V} {a C ε : ℚ} {s : ℕ}

theorem weak (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (he : 0 < (ε:ℝ)) (ha : 1 ≤ (a:ℝ)) (hc : 1 ≤ (C:ℝ))
    (hs : 1 / (ε:ℝ)^2 ≤ (a:ℝ) * (s+1))
    (pr : ∃ d, Pseudo G.adj d s (C * Calibration.W G)) :
    let Y := solve e q U A false a C ε s
    Y.partition.k ≤ 2 ^ ⌊1 / (ε:ℝ)^2⌋₊ ∧
    Weak G Y (κ * (17 * Calibration.tolerance G a C ε)) := by
  let η := (RefineRun.tolerance A a C ε).1
  let k := Calibration.weakSteps ε s
  have eq : (η:ℝ) = Calibration.tolerance G a C ε := tolerance_eq hg _ _ _
  obtain ⟨hn,cal⟩ := Calibration.prepare G he ha hc hs (h:=k)
    (by unfold k Calibration.weakSteps; omega)
  rw [← eq] at hn cal
  have hK : 1 ≤ (κ:ℝ) := by exact_mod_cast hk
  dsimp only [solve]
  rw [(depth_eq ε s).1,← eq]
  change (generate e q U A false η k).partition.k ≤ _ ∧
    Weak G (generate e q U A false η k) _
  by_cases ok : 0 < k ∧ 0 < η
  · rw [max_eq_left ok.1] at cal
    obtain ⟨Q,impl,oracle⟩ := bridge hk hq
    obtain ⟨d,hd⟩ := pr
    have shrunk := pseudo_mono _ hd (show k ≤ s from min_le_left _ _)
    obtain ⟨bound,proof⟩ := weak_generate e U hg impl ok.2 ok.1 ⟨d,shrunk⟩ cal
      (zero_le_one.trans hK) oracle
    refine ⟨bound.trans ?_,proof⟩
    rw [show 4 = (2:ℕ)^2 by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold k Calibration.weakSteps; omega)
  · rw [generate,ite_eq_right ok]
    have stop : ¬ (0 < k ∧ 0 < (η:ℝ)) := fun h => ok ⟨h.1,Rat.cast_pos.mp h.2⟩
    exact ⟨Nat.one_le_pow _ _ (by decide),_,empty_ok,fun D => (Calibration.rect_bound _ D).trans
      (Calibration.small_case G hc hK (by norm_num) hn cal stop)⟩

theorem strong (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (he : 0 < (ε:ℝ)) (ha : 1 ≤ (a:ℝ)) (hc : 1 ≤ (C:ℝ))
    (hs : 1 / (ε:ℝ)^2 ≤ (a:ℝ) * (s+1))
    (pr : ∃ d, Pseudo G.adj d (tw s) (C * Calibration.W G)) :
    let Y := solve e q U A true a C ε s
    Y.partition.k ≤ tw ⌊1 / (ε:ℝ)^2⌋₊ ∧
    Strong G Y (κ * (11 * Calibration.tolerance G a C ε)) := by
  let η := (RefineRun.tolerance A a C ε).1
  let k := Calibration.strongSteps ε s
  have eq : (η:ℝ) = Calibration.tolerance G a C ε := tolerance_eq hg _ _ _
  obtain ⟨hn,cal⟩ := Calibration.prepare G he ha hc hs (h:=k)
    (by unfold k Calibration.strongSteps; omega)
  rw [← eq] at hn cal
  have hK : 1 ≤ (κ:ℝ) := by exact_mod_cast hk
  dsimp only [solve]
  rw [(depth_eq ε s).2,← eq]
  change (generate e q U A true η k).partition.k ≤ _ ∧
    Strong G (generate e q U A true η k) _
  by_cases ok : 0 < k ∧ 0 < η
  · rw [max_eq_left ok.1] at cal
    obtain ⟨Q,impl,oracle⟩ := bridge hk hq
    obtain ⟨d,hd⟩ := pr
    have hp := ok.1
    have ht : 5*k+4 ≤ s := by unfold k Calibration.strongSteps at hp ⊢; omega
    have shrunk := pseudo_mono _ hd (tw_mono.monotone ht)
    obtain ⟨bound,proof⟩ := strong_generate e U hg impl ok.2 ok.1 ⟨d,shrunk⟩ cal
      (zero_le_one.trans hK) oracle
    refine ⟨bound.trans (tw_mono.monotone ?_),proof⟩
    unfold k Calibration.strongSteps; omega
  · rw [generate,ite_eq_right ok]
    have stop : ¬ (0 < k ∧ 0 < (η:ℝ)) := fun h => ok ⟨h.1,Rat.cast_pos.mp h.2⟩
    exact ⟨tw_mono.monotone (Nat.zero_le _),_,empty_ok,fun D hD => (tests_le _ hD).trans
      (Calibration.small_case G hc hK (by norm_num) hn cal stop)⟩

end GraphRegularity.Occ
