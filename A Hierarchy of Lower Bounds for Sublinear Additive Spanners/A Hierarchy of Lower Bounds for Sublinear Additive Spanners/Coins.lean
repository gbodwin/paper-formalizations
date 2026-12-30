import Hierarchy.StrictBalls
set_option autoImplicit false
open Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {X : Type}
def bit (P : Prop) : ℝ := if P then 1 else 0
theorem yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
theorem no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
theorem nn (P : Prop) : 0 ≤ bit P := by unfold bit;split <;> norm_num

theorem hit (q : ℝ) (C : Finset X) (x : X) :
    avg C q (fun B => bit (x ∈ B)) = q * bit (x ∈ C) := by
  by_cases h : x ∈ C
  · rw [yes h,mul_one]
    conv_lhs => arg 1; rw [←insert_erase h]
    rw [step (notMem_erase _ _)]
    have nil : avg (C.erase x) q (fun B => bit (x ∈ B)) = 0 := by
      unfold avg
      apply sum_eq_zero
      intro B b
      simp only [no (show x ∉ B from fun e => notMem_erase x C (mem_powerset.mp b e)),mul_zero]
    simp only [nil,yes (mem_insert_self _ _),const,mul_zero,zero_add,mul_one]
  rw [no h,mul_zero]
  apply sum_eq_zero
  intro B b
  simp only [no (show x ∉ B from fun e => h (mem_powerset.mp b e)),mul_zero]

theorem miss (q : ℝ) (D C : Finset X) (sub : D ⊆ C) :
    avg C q (fun B => bit (∀ x ∈ D, x ∉ B)) = (1-q)^D.card := by
  induction D using Finset.induction_on generalizing C with
  | empty => simp [bit,const]
  | @insert x D hx ih =>
    have xc := sub (mem_insert_self x D)
    have sb : D ⊆ C.erase x := by
      intro y h
      exact mem_erase.mpr ⟨by rintro rfl;contradiction, sub (mem_insert_of_mem h)⟩
    conv_lhs => arg 1; rw [←insert_erase xc]
    rw [step (notMem_erase _ _),card_insert_of_notMem hx,pow_succ]
    have a : avg (C.erase x) q (fun B => bit (∀ y ∈ insert x D, y ∉ B)) =
        avg (C.erase x) q (fun B => bit (∀ y ∈ D, y ∉ B)) := by
      apply sum_congr rfl
      intro B b
      have h : x ∉ B := fun e => notMem_erase x C (mem_powerset.mp b e)
      simp [h]
    have b : ∀ B : Finset X, bit (∀ y ∈ insert x D, y ∉ insert x B) = 0 :=
      fun _ => no fun e => e _ (mem_insert_self _ _) (mem_insert_self _ _)
    simp only [a,ih _ sb,b,const]
    ring

variable [Fintype X] {q p : ℝ}
def ex (q p : ℝ) (f : Finset X → Finset X → ℝ) :=
  avg univ q (fun C => avg C p (f C))
def prob (q p : ℝ) (F : Finset X → Finset X → Prop) :=
  ex q p (fun C B => bit (F C B))
structure Rates (q p : ℝ) : Prop where
  q0 : 0 < q
  q1 : q ≤ 1
  p0 : 0 < p
  p1 : p ≤ 1

theorem ex_mono (r : Rates q p) {f g : Finset X → Finset X → ℝ}
    (h : ∀ C B, B ⊆ C → f C B ≤ g C B) : ex q p f ≤ ex q p g := by
  apply Hierarchy.Upper.Promote.mono r.q0.le r.q1
  exact fun C _ => Hierarchy.Upper.Promote.mono r.p0.le r.p1 (h C)

theorem ex_add (q p : ℝ) (f g : Finset X → Finset X → ℝ) :
    ex q p (fun C B => f C B + g C B) = ex q p f + ex q p g := by
  unfold ex
  simp only [add]

theorem ex_sum {Y : Type} (q p : ℝ) (U : Finset Y) (f : Y → Finset X → Finset X → ℝ) :
    ex q p (fun C B => ∑ i ∈ U, f i C B) = ∑ i ∈ U, ex q p (f i) := by
  induction U using Finset.induction_on with
  | empty => simp [ex,const]
  | @insert i U h ih =>
    simp only [sum_insert h,← ih]
    exact ex_add _ _ _ _

theorem union_bound {Y : Type} (r : Rates q p) (U : Finset Y)
    (F : Y → Finset X → Finset X → Prop) {b : ℝ} (h : ∀ i, prob q p (F i) ≤ b) :
    prob q p (fun C B => ∃ i ∈ U, F i C B) ≤ U.card*b := by
  refine le_trans (ex_mono r (g := fun C B => ∑ i ∈ U, bit (F i C B)) ?_) ?_
  · intro C B _
    by_cases e : ∃ i ∈ U, F i C B
    · rw [yes e]
      obtain ⟨i,hi,he⟩ := e
      exact (yes he).symm.le.trans (single_le_sum (f := fun i => bit (F i C B))
        (fun i _ => nn _) hi)
    rw [no e]
    exact sum_nonneg fun _ _ => nn _
  · rw [ex_sum q p U (fun i C B => bit (F i C B))]
    exact (sum_le_sum (s := U) (fun i _ => h i)).trans (by simp)

theorem firstHit (q p : ℝ) (x : X) : prob q p (fun C _ => x ∈ C) = q := by
  simp only [prob,ex,const,hit,yes (mem_univ _),mul_one]

theorem secondHit (q p : ℝ) (x : X) : prob q p (fun _ B => x ∈ B) = p*q := by
  unfold prob ex
  simp only [hit]
  rw [scale _ _ p (fun C => bit (x ∈ C)),hit,yes (mem_univ _),mul_one]
end Lanes
end
