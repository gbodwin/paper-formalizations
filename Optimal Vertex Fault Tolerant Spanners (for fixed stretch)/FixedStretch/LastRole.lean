import FixedStretch.Cascade
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
variable {Y X : Type} [DecidableEq Y] [DecidableEq X]

def Shape (p : Fin 4 → Y → X × X) (y : Y) :=
  (p 0 y).1 = (p 3 y).1 ∧ (p 0 y).2 = (p 1 y).2 ∧
  (p 1 y).1 = (p 2 y).1 ∧ (p 2 y).2 = (p 3 y).2

omit [DecidableEq Y] in
theorem popular (P : Finset (X × X)) (p : Fin 4 → Y → X × X) (S : Finset Y)
    (a d l b : ℕ) (hp : ∀ y ∈ S, ∀ i, p i y ∈ P)
    (hg : Reg S p 3 d b l) (hd : 0 < d) (hden : P.card*d ≤ a*S.card) :
    P.card ≤ (2*a)*(P.filter fun e => d ≤ 2*a*(one S p 3 e).card).card := by
  let Z := P.filter fun e => d ≤ 2*a*(one S p 3 e).card
  have hs : S.card = ∑ e ∈ P, (one S p 3 e).card :=
    (distribution (p 3) P S (fun y hy => hp y hy 3)).symm
  have h : 2*a*S.card ≤ Z.card*(2*a*d)+P.card*d := by
    rw [hs,mul_sum,← sum_filter_add_sum_filter_not P (fun e => d ≤ 2*a*(one S p 3 e).card)]
    apply Nat.add_le_add
    · refine (sum_le_sum (fun e _ => Nat.mul_le_mul_left (2*a)
        (hg.1 3 (by decide) e))).trans_eq ?_
      simp [Z]
    · refine (sum_le_sum (fun e he => (lt_of_not_ge (mem_filter.mp he).2).le)).trans ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  change P.card ≤ 2*a*Z.card
  apply Nat.le_of_mul_le_mul_right _ hd
  nlinarith only [h,hden]

theorem per_role (p : Fin 4 → Y → X × X) (S : Finset Y)
    {d b l : ℕ} (hg : Reg S p 3 d b l)
    (x : X × X) (i : Fin 4) (hi : i < 3) (e : Sym2 X) :
    ((one S p 3 x).filter fun y => s((p i y).1,(p i y).2) = e).card ≤ 2*l := by
  induction e using Sym2.ind with
  | _ a z =>
    have hc (w : X × X) := hg.2 i 3 hi (by decide) w x
    have h' (w : X × X) : (two S p i 3 w x).card ≤ l := by
      simpa only [ite_eq_left (show i.val < 3 by omega)] using hc w
    rw [two_mul]
    apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add (h' (a,z)) (h' (z,a))))
    apply card_le_card
    intro y hy
    obtain ⟨h,he⟩ := mem_filter.mp hy
    obtain ⟨hs,hx⟩ := mem_filter.mp h
    rcases Sym2.eq_iff.mp he with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,Prod.ext h.1 h.2,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,Prod.ext h.1 h.2,hx⟩)

theorem finish (P : Finset (X × X)) (p : Fin 4 → Y → X × X) (S : Finset Y)
    (a d b l f z : ℕ) (hp : ∀ y ∈ S, ∀ i, p i y ∈ P) (shape : ∀ y ∈ S, Shape p y)
    (hg : Reg S p 3 d b l) (hden : P.card*d ≤ a*S.card)
    (hd : 2*a*(f*(6*l)) < d) (hz : 2*a ≤ z) :
    ClassCode P f 0 z (Promise S p 3) := by
  let Z := P.filter fun e => d ≤ 2*a*(one S p 3 e).card
  refine ⟨fun _ => ⟨0,by decide⟩,fun _ => ⟨Z,filter_subset _ _,
    (popular P p S a d l b hp hg (by omega) hden).trans (Nat.mul_le_mul_right _ hz),?_⟩⟩
  rintro G K _ _ _ hK ⟨x,w⟩ he
  let T := one S p 3 (x,w)
  have walk (y) (hy : y ∈ T) :
      p 0 y = (x,(p 0 y).2) ∧ p 1 y = ((p 2 y).1,(p 0 y).2) ∧
      p 2 y = ((p 2 y).1,w) := by
    obtain ⟨hs,hx⟩ := mem_filter.mp hy
    obtain ⟨a₁,a₂,a₃,a₄⟩ := shape y hs
    have hx₁ := congrArg Prod.fst hx
    have hx₂ := congrArg Prod.snd hx
    exact ⟨Prod.ext (a₁.trans hx₁) rfl,Prod.ext a₃ a₂.symm,
      Prod.ext rfl (a₄.trans hx₂)⟩
  refine terminal T (fun y => (p 0 y).2) (fun y => (p 2 y).1) x w f (6*l) G K ?_ ?_ ?_
  · intro y hy
    obtain ⟨a₁,a₂,a₃⟩ := walk y hy
    have h₀ := hK y (mem_filter.mp hy).1 0 (by decide)
    have h₁ := hK y (mem_filter.mp hy).1 1 (by decide)
    have h₂ := hK y (mem_filter.mp hy).1 2 (by decide)
    exact ⟨by rw [a₁] at h₀; exact h₀, (show K.Adj (p 2 y).1 (p 0 y).2 by rw [a₂] at h₁;exact h₁).symm,
      by rw [a₃] at h₂; exact h₂⟩
  · intro e
    let F (i : Fin 4) := T.filter fun y => s((p i y).1,(p i y).2) = e
    have hc (i : Fin 4) (hi : i < 3) : (F i).card ≤ 2*l := per_role p S hg _ i hi e
    have hle : (F 0 ∪ (F 1 ∪ F 2)).card ≤ 6*l := by
      have h₁ := card_union_le (F 0) (F 1 ∪ F 2)
      have h₂ := card_union_le (F 1) (F 2)
      have h₃ := hc 0 (by decide)
      have h₄ := hc 1 (by decide)
      have h₅ := hc 2 (by decide)
      omega
    refine le_trans (card_le_card ?_) hle
    intro y hy
    obtain ⟨hm,he'⟩ := mem_filter.mp hy
    obtain ⟨a₁,a₂,a₃⟩ := walk y hm
    rcases he' with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,by rw [a₁]; exact h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨hm,by rw [a₂,Sym2.eq_swap]; exact h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hm,by rw [a₃]; exact h⟩))
  · exact lt_of_mul_lt_mul_left (hd.trans_le (mem_filter.mp he).2) (Nat.zero_le _)
end FixedStretch.Transfer
