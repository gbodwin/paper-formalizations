import OnlineReachabilityPreservers.PineRound

/-! An occupied forbidden set identifies a single incidence whose removal pays for itself. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


def bill (t : J → Finset V) (w : J → ℝ) (S : Finset V) :=
  ∑ j, if t j ⊆ S then w j else 0

def loadAt (t : J → Finset V) (w : J → ℝ) (e : Finset V) (v : V) :=
  ∑ j, if t j ⊆ e ∧ v ∈ t j then w j else 0

def Covers (F : Finset (Finset V)) (t : J → Finset V) (w : J → ℝ) :=
  ∀ e ∈ F, ∃ v ∈ e, 1 ≤ loadAt t w e v

theorem charge (pos : ∀ j, 0 ≤ w j) {e : Finset V} (part : e ⊆ S) (v : V) :
    bill t w (S.erase v) + loadAt t w e v ≤ bill t w S := by
  unfold bill loadAt
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases sub : t j ⊆ S
  · by_cases hit : v ∈ t j
    · simp [subset_erase,hit,sub]
      split <;> first | exact le_rfl | exact pos j
    simp [subset_erase,hit,sub]
  have miss : ¬ t j ⊆ e := fun h => sub (h.trans part)
  simp [subset_erase,sub,miss]

theorem pay (pos : ∀ j, 0 ≤ w j) (cover : Covers F t w) (S : Finset V) :
    ∃ T ⊆ S, (S.card:ℝ) - bill t w S ≤ T.card ∧ ∀ e ∈ F, ¬ e ⊆ T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ e ∈ F, ¬ e ⊆ S
    · refine ⟨S,Subset.rfl,sub_le_self _ ?_,ok⟩
      exact sum_nonneg fun j _ => ite_nonneg (pos j) le_rfl
    push Not at ok
    obtain ⟨e,m,part⟩ := ok
    obtain ⟨v,on,le⟩ := cover e m
    obtain ⟨T,h,amt,free⟩ := ih _ (erase_ssubset (part on))
    have eq : ((S.erase v).card:ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one (part on)
    refine ⟨T,h.trans (erase_subset ..),?_,free⟩
    linarith only [amt,eq,le,charge (t := t) pos part v]

end
end OnlineReachabilityPreservers.Pine
