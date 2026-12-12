import LightEFTSpanners.CorrectedSplitIncidence

/-! Instantiate the verified even splitting lemma for the current
integer edge table. A vertex of degree below 2k cannot be an endpoint
of a distinct required pair. -/
namespace LightEFTSpanners.Pack
noncomputable section
open Finset HalfSupport EvenSplitting
variable {n k : ℕ} {E : Type*} {G : Net (Fin n) E} {D : Finset E} {z : Fin n}

theorem boundary_rat (G : Net (Fin n) E) (D : Finset E) (S : Finset (Fin n)) :
    ((boundary G D S).card:ℚ) =
      row (fun i : D => (G i.val).1) (fun i => (G i.val).2) (fun _ => 1) S := by
  rw [boundary_sum]
  push_cast
  unfold row
  symm
  refine sum_bij (fun i _ => i.val) (fun i _ => i.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e,he⟩,mem_univ _,rfl⟩) ?_
  intro i _
  simp only [mul_one,mark,Across]
  split <;> simp_all

theorem boundary_dom (G : Net (Fin n) E) (D : Finset E)
    {S T P Q : Finset (Fin n)} (hd : Dominates S T P Q) :
    ((boundary G D P).card:ℤ) + (boundary G D Q).card ≤
      (boundary G D S).card + (boundary G D T).card := by
  have hr : ((boundary G D P).card:ℚ) + (boundary G D Q).card ≤
      (boundary G D S).card + (boundary G D T).card := by
    simp only [boundary_rat]
    exact dominates_row hd fun _ => zero_le_one
  exact_mod_cast hr

def need (G : Net (Fin n) E) (D : Finset E) (k : ℕ) :=
  requirement (Robust G D (2*k)) k

theorem need_le (hl : (incident G D z).card < 2*k) (S : Finset (Fin n)) :
    need G D k S ≤ (boundary G D (S.erase z)).card := by
  classical
  unfold need requirement
  split
  · rename_i h
    obtain ⟨a,b,hp,hc⟩ := h
    have he := robust_iff.mp hp {z} hl
    have hs : Cross (S.erase z) a b := by
      simp only [Cross,mem_erase,mem_singleton] at *
      grind
    exact_mod_cast hp _ hs
  · exact Int.natCast_nonneg _

theorem need_bound {S : Finset (Fin n)} {a b : Fin n} (h : Robust G D (2*k) a b)
    (hc : Cross S a b) : (2*k:ℤ) ≤ need G D k S := by
  classical
  have he : EvenSplitting.Separates (Robust G D (2*k)) S := ⟨a,b,h,hc⟩
  simp [need,requirement,he]

variable [DecidableEq E]

def deficit (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) (S : Finset (Fin n)) :=
  need G D k S - (boundary G (core G D z) S).card

theorem skew_deficit (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) :
    SkewSupermodular (deficit G D k z) := by
  intro S T
  unfold deficit need
  rcases requirement_skew (Robust G D (2*k)) k S T with h|h
  · left
    have hd := boundary_dom G (core G D z) (cut_pairs S T).1
    omega
  · right
    have hd := boundary_dom G (core G D z) (cut_pairs S T).2
    omega

theorem partner (he : EvenNet G D) (hl : (incident G D z).card < 2*k)
    (i : incident G D z) :
    ∃ j : incident G D z, j ≠ i ∧ ∀ S : Finset (Fin n), z ∉ S →
      far G D z i ∈ S → far G D z j ∈ S →
        need G D k S + 2 ≤ (boundary G D S).card := by
  have hcov (S) : deficit G D k z S ≤ mass (far G D z) S := by
    have hh := need_le hl S
    rw [decomposition] at hh
    unfold deficit
    omega
  have hsym (S) : deficit G D k z Sᶜ = deficit G D k z S := by
    rw [deficit,deficit,boundary_compl,need,requirement_compl]
  have heven (S) : Even (mass (far G D z) S - deficit G D k z S) := by
    have hh : Even ((boundary G D (S.erase z)).card:ℤ) := by exact_mod_cast he (S.erase z)
    have hv := hh.sub (requirement_even (Robust G D (2*k)) k S)
    rw [decomposition] at hv
    convert hv using 1
    unfold deficit need
    ring
  have hc : 2 ≤ Fintype.card ↥(incident G D z) := by
    rw [Fintype.card_coe]
    have hp := card_pos.mpr (show (incident G D z).Nonempty from ⟨_,i.property⟩)
    obtain ⟨m,hm⟩ := he {z}
    change (incident G D z).card = _ at hm
    omega
  obtain ⟨j,hj,h⟩ := exists_admissible_partner (far G D z) (deficit G D k z)
    hcov hsym (skew_deficit _ _ _ _) heven hc i
  refine ⟨j,hj,fun S hz hi hj' => ?_⟩
  have hs := h S hi hj'
  have hd := decomposition G D z S
  rw [erase_eq_of_notMem hz] at hd
  unfold deficit at hs
  omega

end
end LightEFTSpanners.Pack
