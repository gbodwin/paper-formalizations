import OnlineReachabilityPreservers.FullSevenCoverBits

/-! Two deletion rules for a collection of paired choices.
Each marked source must lose itself or its target. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
open Finset
variable {α K : Type*} [Fintype α] [Fintype K] [DecidableEq α] [DecidableEq K]

structure Choices (α K : Type*) where
  active : Finset α
  key : α → K
  side : α → Bool
  dest : α → α
  apart : ∀ t ∈ active, key t ≠ key (dest t)
  second : ∀ t ∈ active, dest t ∈ active → dest (dest t) ≠ t →
    key t ≠ key (dest (dest t))

namespace Choices
variable (c : Choices α K)

def mark (σ : Option K → Bool) (t : α) : Prop := σ (some (c.key t)) = c.side t

noncomputable def tie (t : α) : Bool :=
  decide (Fintype.equivFin α t < Fintype.equivFin α (c.dest t))

def guardKey (t : α) : Option K :=
  if c.dest t ∈ c.active ∧ c.dest (c.dest t) ≠ t then some (c.key (c.dest (c.dest t))) else none

noncomputable def guardBit (t : α) : Bool :=
  if c.dest t ∈ c.active ∧ c.dest (c.dest t) ≠ t then !(c.side (c.dest (c.dest t))) else c.tie t

def save (σ : Option K → Bool) (t : α) : Prop :=
  c.mark σ t ∧ c.mark σ (c.dest t) ∧ σ (c.guardKey t) = c.guardBit t

instance mark_dec (σ : Option K → Bool) (t : α) : Decidable (c.mark σ t) := by
  unfold mark
  infer_instance

noncomputable instance save_dec (σ : Option K → Bool) (t : α) : Decidable (c.save σ t) := by
  unfold save mark
  infer_instance

theorem guard_count (t : α) (ht : t ∈ c.active) :
    8*(∑ σ : Option K → Bool, if c.save σ t then 1 else 0 : ℕ) =
      Fintype.card (Option K → Bool) := by
  classical
  have a : some (c.key t) ≠ some (c.key (c.dest t)) := by simpa using c.apart t ht
  have b : some (c.key t) ≠ c.guardKey t := by
    unfold guardKey
    split
    · next h => simpa using c.second t ht h.1 h.2
    simp
  have d : some (c.key (c.dest t)) ≠ c.guardKey t := by
    unfold guardKey
    split
    · next h => simpa using c.apart _ h.1
    simp
  simpa only [save,mark] using three_bits a b d (c.side t) (c.side (c.dest t)) (c.guardBit t)

omit [Fintype K] [DecidableEq K] in
theorem keep_target {σ : Option K → Bool} {t : α} (h : c.save σ t)
    (ht : t ∈ c.active) (hd : c.dest t ∈ c.active) : ¬ c.save σ (c.dest t) := by
  intro bad
  have a := h.2.2
  by_cases back : c.dest (c.dest t) = t
  · have b := bad.2.2
    have ne : t ≠ c.dest t := fun e => c.apart t ht (congrArg c.key e)
    simp only [guardKey,guardBit,back,ne_eq,not_true_eq_false,and_false,ite_false,tie] at a b
    have diff := (Fintype.equivFin α).injective.ne ne
    rcases lt_or_gt_of_ne diff with lt|gt
    · simp [lt,lt.asymm] at a b
      exact Bool.noConfusion (a.symm.trans b)
    simp [gt,gt.asymm] at a b
    exact Bool.noConfusion (a.symm.trans b)
  simp only [guardKey,guardBit,hd,back,ne_eq,not_false_eq_true,and_self,ite_true] at a
  have b := bad.2.1
  unfold mark at b
  rw [b] at a
  cases he : c.side (c.dest (c.dest t)) <;> simp [he] at a

end Choices
end OnlineReachabilityPreservers.OpenTurn
