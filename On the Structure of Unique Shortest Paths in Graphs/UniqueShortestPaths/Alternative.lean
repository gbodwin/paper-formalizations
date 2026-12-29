import UniqueShortestPaths.Support
import UniqueShortestPaths.Gordan

/-! Algebra of the rerouting certificate. A row is assigned to one commodity.
The new flow is the average of the individual reroutings with normalized coefficients. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I R : Type*} [Fintype V] [Fintype I] [Fintype R]
  {P : I → Path V} {A : R → Vector V}

/-- Lemma 3.10, with row properties isolated. -/
theorem reroute (k : R → I) (hbal : ∀ r, incidence (A r) = 0)
    (hnn : ∀ r, 0 ≤ (P (k r)).flow + A r)
    (hout : ∀ r, ∃ e, (P (k r)).flow e = 0 ∧ 0 < A r e)
    (hc : Certificate A) : ¬ Rigid (multiflow P) := by
  intro hrig
  obtain ⟨y,hy,hn,hz⟩ := hc
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hy
  have hpos : 0 < y r := lt_of_le_of_ne (hn r) (Ne.symm hr)
  let m := ∑ j, y j
  have hm : 0 < m := sum_pos' (fun j _ => hn j) ⟨r,mem_univ _,hpos⟩
  let B := fun (i : I) (j : R) => if k j = i then A j else 0
  let T := fun i j => (P i).flow + B i j
  have hT (i : I) (j : R) : 0 ≤ T i j := by
    by_cases he : k j = i
    · subst i
      simpa [T,B] using hnn j
    · simpa [T,B,he] using (P i).nonneg
  let G := fun i => m⁻¹ • ∑ j, y j • T i j
  have expand (i : I) : G i = (P i).flow + m⁻¹ • ∑ j, y j • B i j := by
    unfold G T
    simp only [smul_add, sum_add_distrib, ← sum_smul]
    rw [show ∑ j, y j = m from rfl, inv_smul_smul₀ hm.ne']
  have hg : Rival (multiflow P) G := by
    refine ⟨fun i e => ?_, fun i => ?_, ?_⟩
    · change 0 ≤ m⁻¹ * (∑ j, y j • T i j) e
      rw [Finset.sum_apply]
      exact mul_nonneg (inv_nonneg.mpr hm.le)
        (sum_nonneg fun j _ => mul_nonneg (hn j) (hT i j e))
    · have hb (j : R) : incidence (B i j) = 0 := by
        unfold B
        split <;> simp [hbal]
      simp [expand, map_sum, hb, multiflow]
    · simp only [expand, sum_add_distrib, ← smul_sum]
      rw [sum_comm (f := fun i j => y j • B i j)]
      have he (j : R) : ∑ i, y j • B i j = y j • A j := by
        simp [B, smul_ite]
      simp only [he, hz, smul_zero, add_zero, multiflow]
  obtain ⟨e,he,hp⟩ := hout r
  have hh : 0 < G (k r) e := by
    change 0 < m⁻¹ * (∑ j, y j • T (k r) j) e
    rw [Finset.sum_apply]
    refine mul_pos (inv_pos.mpr hm) (sum_pos' (fun j _ =>
      mul_nonneg (hn j) (hT (k r) j e)) ⟨r,mem_univ _,mul_pos hpos ?_⟩)
    simpa [T,B,he] using hp
  rw [hrig G hg] at hh
  exact hh.ne' he

end UniqueShortestPaths
