import OnlineReachabilityPreservers.ReefDeletion

/-! Prune to a fixed point. The deletion bound is independent of the
number of rounds and the cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

def Stable (rows : Family n p) (k q : ℕ) (S : Finset (Point n p)) :=
  ∀ e ∈ S, Fintype.card (Palette n p q) < 2*(good rows k q S e).card

variable [NeZero q]

theorem peel (rows : Family n p) (k q : ℕ) [NeZero q] (S : Finset (Point n p)) :
    ∃ A ⊆ S, Stable rows k q A ∧
      Fintype.card (Palette n p q)*S.card ≤
        Fintype.card (Palette n p q)*A.card + 2*potential rows k q S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases done : Stable rows k q S
    · exact ⟨S,Subset.rfl,done,Nat.le_add_right ..⟩
    unfold Stable at done
    push Not at done
    obtain ⟨e,he,low⟩ := done
    obtain ⟨A,part,st,le⟩ := ih (S.erase e) (erase_ssubset he)
    have dec := decrease (rows:=rows) (k:=k) (q:=q) he (not_lt.mpr low)
    refine ⟨A,part.trans (erase_subset ..),st,?_⟩
    rw [show S.card = (S.erase e).card+1 from (card_erase_add_one he).symm,mul_add,mul_one]
    omega

theorem prune (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (q : ℕ) [NeZero q] :
    ∃ A ⊆ S, Stable rows k q A ∧ S.card ≤ A.card + 2*q*B := by
  obtain ⟨A,part,st,le⟩ := peel rows k q S
  let N := Fintype.card (Palette n p q)
  have pos : 0 < N := Fintype.card_pos
  have c : potential rows k q S ≤ N*(q*B) := by
    exact (sum_le_sum (s:=univ) (fun f _ => ceiling ss full sub (q:=q) f)).trans_eq
      (by simp [N])
  refine ⟨A,part,st,Nat.le_of_mul_le_mul_left ?_ pos⟩
  exact le.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 c) _).trans_eq (by unfold N;ring))

theorem supply (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (q : ℕ) [NeZero q] :
    ∃ A ⊆ pieceIncidences rows univ, Stable rows k q A ∧ mass rows ≤ A.card + 2*q*B := by
  simpa only [pieceIncidences_card ss,mass] using prune ss full (Subset.refl _) q

end OnlineReachabilityPreservers.Comparison.Reef
