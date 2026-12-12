import LightEFTSpanners.CorrectedSplitPartner

/-! Splice two incident identifiers. Retain the first for the
new link and remove the second. The other identifiers are unchanged. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {n k : ℕ} {E : Type*} [DecidableEq E]
  {G : Net (Fin n) E} {D : Finset E} {z : Fin n} {i j : E}

def splice (G : Net (Fin n) E) (z : Fin n) (i j : E) : Net (Fin n) E :=
  Function.update G i (other G z i,other G z j)

def toll (G : Net (Fin n) E) (S : Finset (Fin n)) (e : E) : ℕ :=
  if Across G e S then 1 else 0

theorem toll_change (hi : i ∈ incident G D z) (hj : j ∈ incident G D z)
    {S : Finset (Fin n)} (hs : z ∉ S) :
    toll G S i + toll G S j =
      toll (splice G z i j) S i +
        if other G z i ∈ S ∧ other G z j ∈ S then 2 else 0 := by
  classical
  unfold toll
  rw [if_congr (incident_cross hi S) rfl rfl,if_congr (incident_cross hj S) rfl rfl]
  by_cases ha : other G z i ∈ S <;> by_cases hb : other G z j ∈ S <;>
    simp [Across,splice,Cross,hs,ha,hb]

theorem boundary_splice (hi : i ∈ incident G D z) (hj : j ∈ incident G D z)
    (hne : i ≠ j) {S : Finset (Fin n)} (hs : z ∉ S) :
    (boundary G D S).card = (boundary (splice G z i j) (D.erase j) S).card +
      if other G z i ∈ S ∧ other G z j ∈ S then 2 else 0 := by
  have hj' := (mem_filter.mp hj).1
  have hi' : i ∈ D.erase j := mem_erase.mpr ⟨hne,(mem_filter.mp hi).1⟩
  have hh : ∑ e ∈ (D.erase j).erase i, toll (splice G z i j) S e =
      ∑ e ∈ (D.erase j).erase i, toll G S e := by
    apply sum_congr rfl
    intro e he
    have heq : splice G z i j e = G e := Function.update_of_ne (mem_erase.mp he).1 _ _
    have hc : Across (splice G z i j) e S ↔ Across G e S := by unfold Across; rw [heq]
    exact if_congr hc rfl rfl
  have h1 := add_sum_erase D (toll G S) hj'
  have h2 := add_sum_erase _ (toll G S) hi'
  have h3 := add_sum_erase _ (toll (splice G z i j) S) hi'
  have hc := toll_change hi hj hs
  rw [boundary_sum,boundary_sum]
  change ∑ e ∈ D, toll G S e = (∑ e ∈ D.erase j, toll (splice G z i j) S e) + _
  omega

theorem EvenNet.splice_even (h : EvenNet G D) (hi : i ∈ incident G D z)
    (hj : j ∈ incident G D z) (hne : i ≠ j) :
    EvenNet (splice G z i j) (D.erase j) := by
  have hh (S : Finset (Fin n)) (hs : z ∉ S) :
      Even (boundary (splice G z i j) (D.erase j) S).card := by
    have hc := h S
    rw [boundary_splice hi hj hne hs] at hc
    split at hc
    · obtain ⟨m,hm⟩ := hc
      exact ⟨m-1,by omega⟩
    · simpa using hc
  intro S
  by_cases hs : z ∈ S
  · simpa only [boundary_compl] using hh Sᶜ (by simpa using hs)
  · exact hh S hs

end LightEFTSpanners.Pack
