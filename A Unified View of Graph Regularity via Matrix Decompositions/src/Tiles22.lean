import Leverage22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type}
abbrev Region (U V : Type) := U × V → Prop

inductive Tiles : Region U V → ℕ → Prop
| single (P : U → Prop) (Q : V → Prop) : Tiles (fun p => P p.1 ∧ Q p.2) 1
| plus {D E : Region U V} {k l : ℕ} (h : Tiles D k) (g : Tiles E l)
    (sep : ∀ p, D p → E p → False) : Tiles (fun p => D p ∨ E p) (k+l)

theorem Tiles.change {D E : Region U V} {k : ℕ} (h : Tiles D k)
    (he : ∀ p, D p ↔ E p) : Tiles E k := by
  rwa [← show D = E from funext fun p => propext (he p)]

theorem Tiles.meet {D E : Region U V} {k l : ℕ} (h : Tiles D k) (g : Tiles E l) :
    Tiles (fun p => D p ∧ E p) (k*l) := by
  induction h with
  | single P Q =>
    rw [one_mul]
    induction g with
    | single P' Q' =>
      exact (Tiles.single (fun x => P x ∧ P' x) (fun y => Q y ∧ Q' y)).change (by intro; tauto)
    | plus _ _ sep ih ig =>
      exact (ih.plus ig (fun p a b => sep p a.2 b.2)).change (by intro; tauto)
  | plus _ _ sep ih ig =>
    rw [add_mul]
    exact (ih.plus ig (fun p a b => sep p a.1 b.1)).change (by intro; tauto)

def part (D : Region U V) (X : U × V → ℝ) (p : U × V) := if D p then X p else 0
def clip (b : Box U V) (P : U → Prop) (Q : V → Prop) : Box U V :=
  ⟨fun x => b.row x ∧ P x, fun y => b.col y ∧ Q y,b.c⟩

theorem clip_eval (b : Box U V) (P : U → Prop) (Q : V → Prop) (p : U × V) :
    (clip b P Q).atP p = if P p.1 ∧ Q p.2 then b.atP p else 0 := by
  have e : (clip b P Q).hit p ↔ (P p.1 ∧ Q p.2) ∧ b.hit p := by simp only [clip,Box.hit]; tauto
  simp only [Box.atP,e]
  by_cases h : P p.1 ∧ Q p.2 <;> simp [h,clip]

variable [Fintype I] [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}
def area (u : U → ℝ) (v : V → ℝ) (D : Region U V) :=
  ∑ x, ∑ y, if D (x,y) then u x*v y else 0

theorem onTiles (hu : Prob u) (hv : Prob v) {r : ℕ} (hr : 0 < r)
    (A : I → Box U V) (hi : Fintype.card I ≤ r) (hd : depthTwo A)
    {D : Region U V} {k : ℕ} (hs : Tiles D k) {t : ℝ} (ht : 0 < t)
    (hx : ∀ p, D p → |value A p| < t) :
    Bound u v (part D (value A)) (2*k*r+18*√r*t*area u v D) := by
  induction hs with
  | single P Q =>
    obtain ⟨J,inst,B,hc,h⟩ := local_sum A hr hi hd ht
    let F := fun j => clip (B j) P Q
    have eq : value F = part (fun p => P p.1 ∧ Q p.2) (value A) := by
      funext p
      simp only [part,value,F,clip_eval]
      by_cases e : P p.1 ∧ Q p.2
      · simp only [e]
        exact (h p (hx p e)).1
      · simp [e]
    rw [← eq]
    apply (split_terms hu hv F).mono
    apply add_le_add
    · simpa using (show (Fintype.card J:ℝ) ≤ 2*r by exact_mod_cast hc)
    rw [sum_vol,area,mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    simp only [F,clip_eval]
    by_cases e : P x ∧ Q y
    · simp only [e]
      rw [mul_comm (18*√r*t)]
      exact mul_le_mul_of_nonneg_left (h (x,y) (hx _ e)).2 (mul_nonneg (hu.1 _) (hv.1 _))
    · simp [e]
  | @plus D E k l _ _ sep ih ig =>
    have eq : part (fun p => D p ∨ E p) (value A) =
        fun p => part D (value A) p + part E (value A) p := by
      funext p
      by_cases h : D p
      · simp [part,h,show ¬ E p from sep p h]
      · simp [part,h]
    have he : area u v (fun p => D p ∨ E p) = area u v D + area u v E := by
      simp only [area,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : D (x,y)
      · simp [h,show ¬ E (x,y) from sep _ h]
      · simp [h]
    rw [eq,he,Nat.cast_add]
    exact ((ih (fun p h => hx p (.inl h))).add (ig (fun p h => hx p (.inr h)))).mono
      (by apply le_of_eq; ring)
end Wrap
