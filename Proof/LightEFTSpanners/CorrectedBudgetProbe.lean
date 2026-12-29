import LightEFTSpanners.CorrectedAffordableHalf

/-! Buy one edge at a time under an integer budget. A decision
procedure may overrun the scaled threshold by one unit. The next
round charges this possible error whether or not it was incurred. -/
namespace LightEFTSpanners.SeedBudget
open Finset SeedRounding
variable {A : Type*} [DecidableEq A]

def paid (w : A → ℕ) (F : Finset A) := ∑ e ∈ F, w e
def rates (w : A → ℕ) (H : ℕ) (e : A) : ℚ := ↑(H*w e)
def cost (E : Finset A) (w : A → ℕ) (H : ℕ) (F : Finset A) (x : A → ℚ) :=
  (↑(H * paid w F) : ℚ) + 2 * remaining E F (rates w H) x

def Possible (E : Finset A) (C : Set (Finset A)) (k : ℕ) (w : A → ℕ) (H : ℕ)
    (F : Finset A) (e : A) (T : ℕ) :=
  ∃ x, Feasible C k F x ∧ 1 ≤ 2*x e ∧ cost E w H F x ≤ T

abbrev Probe (A : Type*) := Finset A → A → ℕ → Bool

structure Accurate (E : Finset A) (C : Set (Finset A)) (k : ℕ) (w : A → ℕ)
    (H : ℕ) (test : Probe A) : Prop where
  yes : ∀ F ⊆ E, ∀ e ∈ E, e ∉ F → ∀ T, Possible E C k w H F e T → test F e T = true
  sound : ∀ F ⊆ E, ∀ e ∈ E, e ∉ F → ∀ T, test F e T = true → Possible E C k w H F e (T+1)

def pick (es : List A) (test : Probe A) (F : Finset A) (T : ℕ) :=
  es.find? fun e => decide (e ∉ F) && test F e T

def round (es : List A) (test : Probe A) (F : Finset A) (T : ℕ) :=
  match pick es test F T with
  | none => F
  | some e => insert e F

def loop (es : List A) (test : Probe A) (B : ℕ) : ℕ → Finset A :=
  Nat.rec ∅ (fun r F => round es test F (B+r))

variable {E F R : Finset A} {C : Set (Finset A)} {k H T : ℕ} {w : A → ℕ}
  {e : A} {x : A → ℚ} {es : List A} {test : Probe A}

theorem pay_half (he : e ∈ E) (hn : e ∉ F) (hh : 1 ≤ 2*x e) :
    cost E w H (insert e F) x ≤ cost E w H F x := by
  have hd : remaining E F (rates w H) x =
      rates w H e * x e + remaining E (insert e F) (rates w H) x := by
    unfold remaining
    rw [← add_sum_erase E _ he]
    conv_rhs => arg 2; rw [← add_sum_erase E _ he]
    simp only [hn,ite_false,mem_insert_self,ite_true,zero_add]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    simp [(mem_erase.mp hf).1]
  have hp : 0 ≤ rates w H e := Nat.cast_nonneg _
  unfold cost
  rw [hd,paid,sum_insert hn,Nat.mul_add,Nat.cast_add]
  change rates w H e + ↑(H * paid w F) + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left hh hp]

theorem cost_nonneg (hx : Feasible C k F x) :
    (↑(H*paid w F) : ℚ) ≤ cost E w H F x :=
  le_add_of_nonneg_right (mul_nonneg (by decide)
    (remaining_nonneg (fun _ _ => Nat.cast_nonneg _) hx))

theorem bit_budget (hr : R ⊆ E) (w : A → ℕ) (H : ℕ) :
    cost E w H ∅ (bit R) = ↑(H*(2*paid w R)) := by
  rw [cost,bit_cost hr]
  simp only [paid,rates,sum_empty,mul_zero,Nat.cast_zero,zero_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sum,← mul_sum]
  ring

theorem pick_info (h : pick es test F T = some e) :
    e ∈ es.toFinset ∧ e ∉ F ∧ test F e T = true := by
  unfold pick at h
  have ht := List.find?_some h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ⟨List.mem_toFinset.mpr (List.mem_of_find?_eq_some h),ht⟩

theorem accepted (h : Accurate es.toFinset C k w H test) (hf : F ⊆ es.toFinset)
    (hp : pick es test F T = some e) :
    insert e F ⊆ es.toFinset ∧ (insert e F).card = F.card+1 ∧
    ∃ x, Feasible C k (insert e F) x ∧ cost es.toFinset w H (insert e F) x ≤ ↑(T+1) := by
  obtain ⟨he,hn,ht⟩ := pick_info hp
  obtain ⟨x,hx,hh,hc⟩ := h.sound F hf e he hn T ht
  exact ⟨insert_subset he hf,card_insert_of_notMem hn,x,
    feasible_mono hx (subset_insert _ _),(pay_half he hn hh).trans hc⟩

end LightEFTSpanners.SeedBudget
