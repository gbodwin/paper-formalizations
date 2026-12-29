import Greedy22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I : Type}

def Laminar (F : Finset (Finset I)) :=
  ∀ S ∈ F, ∀ T ∈ F, ∀ i ∈ S, i ∈ T → S ⊆ T ∨ T ⊆ S

theorem Laminar.count (W : Finset I) (F : Finset (Finset I))
    (hf : Laminar F) (hs : ∀ S ∈ F, 1 < S.card ∧ S ⊆ W) :
    F.card ≤ W.card := by
  induction W using Finset.strongInductionOn generalizing F with
  | _ W ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨S,hS,hmin⟩ := F.exists_min_image card h
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (hs S hS).1
    let G := F.erase S
    let f := fun T : Finset I => T.erase i
    have hw : i ∈ W := (hs S hS).2 hi
    have meet {T : Finset I} (ht : T ∈ G) {k : I} (hk : k ∈ S) (hkt : k ∈ T) :
        S ⊂ T := by
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      rcases hf S hS T ht' k hk hkt with hh|hh
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨hh,Ne.symm hne⟩
      · exact (hne (eq_of_subset_of_card_le hh (hmin T ht'))).elim
    have inj : Set.InjOn f ↑G := by
      have marker (T : Finset I) (ht : T ∈ G) : i ∈ T ↔ j ∈ f T :=
        ⟨fun he => mem_erase.mpr ⟨hij.symm,(meet ht hi he).1 hj⟩,
         fun he => (meet ht hj (mem_erase.mp he).2).1 hi⟩
      intro T hT U hU he
      ext k
      by_cases hk : k = i
      · rw [hk,marker T hT,marker U hU,he]
      · have hh : k ∈ f T ↔ k ∈ f U := by rw [he]
        simpa [f,hk] using hh
    have lam : Laminar (G.image f) := by
      intro T hT U hU k hx hy
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hU
      exact (hf P (mem_erase.mp hP).2 Q (mem_erase.mp hQ).2 k
        (mem_erase.mp hx).2 (mem_erase.mp hy).2).imp
        (fun h => erase_subset_erase i h) (fun h => erase_subset_erase i h)
    have small : ∀ T ∈ G.image f, 1 < T.card ∧ T ⊆ W.erase i := by
      intro T hT
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hT
      obtain ⟨ha,hb⟩ := hs P (mem_erase.mp hP).2
      refine ⟨?_,erase_subset_erase i hb⟩
      unfold f
      by_cases he : i ∈ P
      · have := card_lt_card (meet hP hi he)
        have := (hs S hS).1
        have := card_erase_add_one he
        omega
      · rwa [erase_eq_of_notMem he]
    have bound := ih (W.erase i) (erase_ssubset hw) _ lam small
    rw [card_image_of_injOn inj] at bound
    unfold G at bound
    have := card_erase_add_one hS
    have := card_erase_add_one hw
    omega

variable {U V : Type} [Fintype I] [Fintype U] [Fintype V]

def crowds (A : I → Box U V) : Finset (Finset I) :=
  (univ.image (active A)).filter fun S => 2 < S.card

theorem is_crowd (A : I → Box U V) (S : Finset I) :
    S ∈ crowds A ↔ (∃ p, active A p = S) ∧ 2 < S.card := by
  simp [crowds]

theorem few (A : I → Box U V) (h : Laminar (crowds A)) :
    (crowds A).card ≤ Fintype.card I := by
  rw [← card_univ]
  exact Laminar.count univ _ h fun S hs =>
    ⟨lt_trans (by decide : 1 < 2) ((is_crowd A S).mp hs).2, subset_univ _⟩
end Wrap
