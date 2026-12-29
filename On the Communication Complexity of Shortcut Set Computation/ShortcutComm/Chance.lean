import ShortcutComm.Protocol
import ShortcutComm.Sampling
import Mathlib.Data.Finset.Prod

/-! Public uniform choices after a deterministic public transcript, and
exact finite union bounds. The random choice can depend on the transcript.
No private inputs are available to the sampler. -/

namespace ShortcutComm

noncomputable section
open Classical

/-- A public first stage, a shared uniform sample and a bit-level continuation.
The support is required to be nonempty even at unreachable public states. -/
structure Public (A B Y Ω H : Type) where
  pre : Protocol A B Y
  space : Y → Finset Ω
  nonempty : ∀ y, (space y).Nonempty
  post : Y → Ω → Protocol A B H

namespace Public
variable {A B Y Ω H : Type}

def coins (p : Public A B Y Ω H) (a : A) (b : B) := p.space (p.pre.out a b)

def run (p : Public A B Y Ω H) (ω : Ω) : Protocol A B H :=
  p.pre.bind (fun y => p.post y ω)

theorem run_cost (p : Public A B Y Ω H) (ω : Ω) (a : A) (b : B) :
    (p.run ω).cost a b = p.pre.cost a b + (p.post (p.pre.out a b) ω).cost a b := by
  rw [run,Protocol.cost_bind]

theorem run_out (p : Public A B Y Ω H) (ω : Ω) (a : A) (b : B) :
    (p.run ω).out a b = (p.post (p.pre.out a b) ω).out a b := by
  rw [run,Protocol.out_bind]

end Public

namespace Chance
variable {α β ι : Type} {s : Finset α} {t : Finset β} {p q : α → Prop}
  {a b d : ℕ}

def bad (s : Finset α) (p : α → Prop) : Finset α := s.filter fun x => ¬p x

@[simp] theorem mem_bad {x : α} : x ∈ bad s p ↔ x ∈ s ∧ ¬p x := by simp [bad]

/-- Failure probability at most a/d, in cross-multiplied form. -/
def Bound (s : Finset α) (p : α → Prop) (a d : ℕ) : Prop :=
  d * (bad s p).card ≤ a * s.card

theorem sure (h : ∀ x ∈ s, p x) (a d : ℕ) : Bound s p a d := by
  have hb : bad s p = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have h' := mem_bad.mp hx
    exact h'.2 (h x h'.1)
  simp [Bound,hb]

theorem Bound.mono (h : Bound s p a d) (hp : ∀ x ∈ s, p x → q x) : Bound s q a d := by
  have hs : bad s q ⊆ bad s p := by
    intro x hx
    obtain ⟨hx,hq⟩ := mem_bad.mp hx
    exact mem_bad.mpr ⟨hx, fun he => hq (hp x hx he)⟩
  exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs)) h

theorem Bound.weaken (h : Bound s p a d) (hab : a ≤ b) : Bound s p b d :=
  le_trans h (Nat.mul_le_mul_right _ hab)

theorem Bound.and (h : Bound s p a d) (k : Bound s q b d) :
    Bound s (fun x => p x ∧ q x) (a+b) d := by
  have hs : bad s (fun x => p x ∧ q x) ⊆ bad s p ∪ bad s q := by
    intro x hx
    obtain ⟨hx,hbad⟩ := mem_bad.mp hx
    by_cases hp : p x
    · exact Finset.mem_union_right _ (mem_bad.mpr ⟨hx, fun hq => hbad ⟨hp,hq⟩⟩)
    · exact Finset.mem_union_left _ (mem_bad.mpr ⟨hx,hp⟩)
  refine le_trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card hs)
    (Finset.card_union_le _ _))) ?_
  rw [Nat.mul_add,Nat.add_mul a b]
  exact Nat.add_le_add h k

theorem Bound.left (h : Bound s p a d) (t : Finset β) :
    Bound (s ×ˢ t) (fun e => p e.1) a d := by
  have he : bad (s ×ˢ t) (fun e => p e.1) = bad s p ×ˢ t := by
    ext; simp [and_assoc,and_comm]
  rw [Bound,he,Finset.card_product,Finset.card_product,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem Bound.right {q : β → Prop} (h : Bound t q a d) (s : Finset α) :
    Bound (s ×ˢ t) (fun e => q e.2) a d := by
  have he : bad (s ×ˢ t) (fun e => q e.2) = s ×ˢ bad t q := by
    ext; simp [and_assoc]
  rw [Bound,he,Finset.card_product,Finset.card_product,Nat.mul_left_comm d,
    Nat.mul_left_comm a]
  exact Nat.mul_le_mul_left _ h

theorem all (u : Finset ι) (P : ι → α → Prop) (h : ∀ i, Bound s (P i) a d) :
    Bound s (fun x => ∀ i ∈ u, P i x) (u.card*a) d := by
  induction u using Finset.induction_on with
  | empty => exact sure (by simp) _ _
  | @insert i u hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine (ih.and (h i)).mono ?_
    intro x _ hx j hj
    rcases Finset.mem_insert.mp hj with he | hj
    · subst j; exact hx.2
    · exact hx.1 j hj

theorem forall_finite [Fintype ι] (P : ι → α → Prop) (h : ∀ i, Bound s (P i) a d) :
    Bound s (fun x => ∀ i, P i x) (Fintype.card ι*a) d := by
  simpa using all Finset.univ P h

theorem hit [DecidableEq α] (s u : Finset α) {D : ℕ} (hd : 0 < D)
    (hu : u ⊆ s) (hg : D ≤ 16*u.card) (h : ℕ) :
    Bound (Sampling.samples s D h) (fun t => ∃ x ∈ t, x ∈ u) 1 (2^h) := by
  have he : bad (Sampling.samples s D h) (fun t => ∃ x ∈ t, x ∈ u) =
      ((Sampling.samples s D h).filter fun t => Disjoint t u) := by
    ext t
    simp [Finset.disjoint_left]
  rw [Bound,he,Nat.one_mul]
  exact Sampling.miss _ _ hd hu hg h

end Chance
end
end ShortcutComm
