import LocalError.Prepare
import LocalError.Plan

namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {ε : ℝ}
  {M R : ℕ} {I : Finset (Sym2 V)}

/-- Ordered completion. The score threshold only increases between
iterations. A pair is inspected at the minimum remaining local peak. -/
theorem complete {c : ℝ} (P : Finset (V × V)) (W : V × V → ℝ) (he : 0 ≤ ε)
    (stepper : ∀ z ∈ P, ∀ K, I ⊆ K → N.Valid K → ¬N.Good K z c →
      ∃ J, N.Valid J ∧ K ⊆ J ∧ N.Pays K J M R ε (W z) ∧ N.Good J z c)
    (H : Finset (Sym2 V)) (hi : I ⊆ H) (hv : N.Valid H)
    (w : ℝ) (hw : ∀ z ∈ P, w ≤ W z) :
    ∃ J, H ⊆ J ∧ N.Spans P J c ∧
      M*J.card + 72*N.score H R ε w ≤
      M*H.card + 72*(Fintype.card V*(Fintype.card V*(R+1))) := by
  induction P using Finset.strongInductionOn generalizing H w with
  | _ P ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨z,hz,hmin⟩ := exists_min_image P W hp
      have entry : ∃ K, N.Valid K ∧ H ⊆ K ∧ N.Pays H K M R ε (W z) ∧ N.Good K z c := by
        by_cases hg : N.Good H z c
        · exact ⟨H,hv,Subset.rfl,le_rfl,hg⟩
        exact stepper z hz H hi hv hg
      obtain ⟨K,hK,inc,cost,hg⟩ := entry
      obtain ⟨J,hJ,hsp,hc⟩ := ih (P.erase z) (erase_ssubset hz)
        (fun a ha => stepper a (mem_of_mem_erase ha)) K (hi.trans inc) hK (W z)
        (fun a ha => hmin a (mem_of_mem_erase ha))
      refine ⟨J,inc.trans hJ,⟨hsp.1,?_⟩,?_⟩
      · intro a ha
        by_cases h : a = z
        · subst a
          exact hg.mono hJ
        exact hsp.2 a (mem_erase.mpr ⟨h,ha⟩)
      have hscore := score_mono N (Subset.refl H) R he (hw z hz)
      unfold Pays at cost
      omega
    · have heq := not_nonempty_iff_eq_empty.mp hp
      subst P
      exact ⟨H,Subset.rfl,⟨hv,by simp⟩,
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (score_bound N H R ε w)) _⟩

theorem sixBudget (N : Network V) (P : Finset (V × V)) (d m : ℕ)
    (he : 0 ≤ ε) (hR : 8 ≤ R*ε) :
    ∃ J, N.Spans P J (6+ε) ∧
      d^2*(m+1)*J.card ≤ d^2*(m+1)*(Fintype.card V*d + P.card*(2*m)) +
        72*(Fintype.card V*(Fintype.card V*(R+1))) := by
  obtain ⟨H,hH,hc,hL⟩ := N.initLight d
  choose F W hF hf hw h using prepare hL m he hR
  let I := H ∪ P.biUnion F
  have hi : N.Valid I := hH.union (validUnion P hF)
  have hsize : I.card ≤ Fintype.card V*d + P.card*(2*m) :=
    (card_union_le _ _).trans (Nat.add_le_add hc
      (card_biUnion_le_card_mul P F _ (fun z _ => hf z)))
  obtain ⟨J,_,hs,hb⟩ := complete (c := 6+ε) (I := I) (M := d^2*(m+1)) (R := R) P W he
    (fun z hz K inc => h z K (subset_union_left.trans inc)
      ((inUnion F hz).trans (subset_union_right.trans inc)))
    I Subset.rfl hi 0 (fun z _ => hw z)
  exact ⟨J,hs,(Nat.le_add_right _ _).trans
    (hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsize) _))⟩

end LocalError.Network
