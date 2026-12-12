import LightEFTSpanners.FiniteProductLaw
import Mathlib.Tactic.Linarith

/-! A fixed block of independent inputs may report rejection. Successful
output mass is exactly a common scalar times the target law. This stronger
identity controls all events without discarding the rejected inputs. -/
namespace LightEFTSpanners.Fair
open Finset FiniteProbability
variable {Ω α β J : Type*}

structure Decoder (Ω α : Type*) where
  ok : Ω → Bool
  value : Ω → α

def Decoder.map (d : Decoder Ω α) (g : α → β) : Decoder Ω β :=
  ⟨d.ok, fun x => g (d.value x)⟩

def Decoder.batch (J : Type*) [Fintype J] [DecidableEq J] (d : Decoder Ω α) :
    Decoder (J → Ω) (J → α) :=
  ⟨fun x => decide (∀ i, d.ok (x i) = true), fun x i => d.value (x i)⟩

variable [Fintype Ω] [Fintype α] [Fintype β] [Fintype J] [DecidableEq J]
attribute [local instance] Classical.propDecidable

def Simulates (d : Decoder Ω α) (p : Law Ω) (q : Law α) (r : ℝ) : Prop :=
  ∀ y, p.prob (fun x => d.ok x = true ∧ d.value x = y) = r*q.mass y

variable {d : Decoder Ω α} {p : Law Ω} {q : Law α} {r : ℝ}

theorem Simulates.event (h : Simulates d p q r) (P : α → Prop) :
    p.prob (fun x => d.ok x = true ∧ P (d.value x)) = r*q.prob P := by
  classical
  calc
    _ = ∑ y, if P y then p.prob (fun x => d.ok x = true ∧ d.value x = y) else 0 := by
      unfold Law.prob
      simp_rw [ite_sum_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (d.value x)]
      · by_cases ho : d.ok x = true <;> simp [ho]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    _ = _ := by
      conv_rhs => unfold Law.prob
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [h y,mul_ite,mul_zero]

theorem Simulates.map (h : Simulates d p q r) (g : α → β) :
    Simulates (d.map g) p (q.map g) r := by
  intro y
  have he := h.event (fun a => g a = y)
  simpa only [Decoder.map,Law.map,Law.bind,Law.prob,Law.pure,mul_ite,mul_one,mul_zero,eq_comm] using he

theorem Simulates.failure (h : Simulates d p q r) (P : α → Prop) :
    p.prob (fun x => d.ok x ≠ true ∨ P (d.value x)) = 1-r+r*q.prob P := by
  have hs := h.event (fun _ => True)
  simp only [and_true,Law.prob_true,mul_one] at hs
  have he := h.event P
  rw [← he]
  have hh : p.prob (fun x => d.ok x ≠ true ∨ P (d.value x)) +
      p.prob (fun x => d.ok x = true) =
      p.prob (fun _ => True) + p.prob (fun x => d.ok x = true ∧ P (d.value x)) := by
    unfold Law.prob
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases ho : d.ok x = true <;> simp [ho,add_comm]
  rw [hs,Law.prob_true] at hh
  linarith

theorem Simulates.batch (h : Simulates d p q r) :
    Simulates (d.batch J) (productLaw p) (productLaw q) (r ^ Fintype.card J) := by
  classical
  intro y
  let term (i : J) (x : Ω) := @ite ℝ (d.ok x = true ∧ d.value x = y i) (Classical.propDecidable _) (p.mass x) 0
  calc
    _ = ∑ x : J → Ω, ∏ i, term i (x i) := by
      unfold Law.prob
      apply sum_congr rfl
      intro x _
      by_cases hall : ∀ i, d.ok (x i) = true ∧ d.value (x i) = y i
      · have hs : (d.batch J).ok x = true := decide_eq_true (fun i => (hall i).1)
        have hv : (d.batch J).value x = y := funext (fun i => (hall i).2)
        rw [ite_eq_left ⟨hs,hv⟩]
        exact prod_congr rfl (fun i _ => (ite_eq_left (hall i)).symm)
      · have hn : ¬((d.batch J).ok x = true ∧ (d.batch J).value x = y) := by
          rintro ⟨ho,hv⟩
          have ha : ∀ i, d.ok (x i) = true := of_decide_eq_true ho
          exact hall (fun i => ⟨ha i,congrFun hv i⟩)
        rw [ite_eq_right hn]
        obtain ⟨i,hi⟩ := not_forall.mp hall
        exact (prod_eq_zero (mem_univ i) (show term i (x i) = 0 from ite_eq_right hi)).symm
    _ = ∏ i, ∑ x, term i x := (Fintype.prod_sum term).symm
    _ = ∏ i, r*q.mass (y i) := prod_congr rfl (fun i _ => h (y i))
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]; rfl

end LightEFTSpanners.Fair
