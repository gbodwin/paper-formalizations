import LightEFTSpanners.CorrectedSplitUpdate

/-! A bounded all-pairs test recognizes the required safe splice.
The even splitting proof gives existence of a passing partner. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {n k : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {z : Fin n} {i j : E}

def Safe (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) (i j : E) :=
  ∀ a b, Robust G D (2*k) a b → Robust (splice G z i j) (D.erase j) (2*k) a b

def safeTest (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (z : Fin n) (i j : E) :=
  (List.finRange n).all fun a => (List.finRange n).all fun b =>
    !(joined G D (2*k) a b) || joined (splice G z i j) (D.erase j) (2*k) a b

theorem safeTest_spec :
    safeTest G D k z i j = true ↔ Safe G D k z i j := by
  simp only [safeTest,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    Safe]
  simp only [← joined_spec]
  simp [or_iff_not_imp_left]

theorem safe_partner (he : EvenNet G D) (hl : (incident G D z).card < 2*k)
    (hi : i ∈ incident G D z) :
    ∃ j ∈ incident G D z, i ≠ j ∧ Safe G D k z i j := by
  obtain ⟨j,hne,hp⟩ := partner he hl ⟨i,hi⟩
  have hn : i ≠ j.val := fun h => hne (Subtype.ext h.symm)
  refine ⟨j.val,j.property,hn,?_⟩
  intro a b hab
  have lower (S : Finset (Fin n)) (hs : z ∉ S) (hc : Cross S a b) :
      2*k ≤ (boundary (splice G z i j.val) (D.erase j.val) S).card := by
    have h := boundary_splice hi j.property hn hs
    split at h
    · rename_i ha
      have h1 := hp S hs ha.1 ha.2
      have h2 := need_bound hab hc
      omega
    · have h0 := hab S hc
      omega
  intro S hs
  by_cases hz : z ∈ S
  · have hc : Cross Sᶜ a b := by
      simp only [Cross,mem_compl] at *
      tauto
    simpa only [boundary_compl] using lower Sᶜ (by simpa using hz) hc
  · exact lower S hz hs

end LightEFTSpanners.Pack
