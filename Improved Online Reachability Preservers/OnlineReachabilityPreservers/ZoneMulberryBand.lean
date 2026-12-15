import OnlineReachabilityPreservers.ZoneMulberrySelect

/-! A factor-two band at any positive integer multiple of the original cap
cannot contain even a third of the mass in a failed instance. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

def Wide (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  ∃ (B : Finset (Fin p)) (r : ℕ), 0 < r ∧
    333*(p*M) ≤ 1000*bandMass rows M r B ∧ 31*(r*M*B.card) ≤ 16*bandMass rows M r B

def inside (L x : ℕ) : Prop := L ≤ 2*x ∧ x ≤ L
instance (L x : ℕ) : Decidable (inside L x) := by unfold inside; infer_instance

def window (rows : Fin p → List (Fin n)) (M r : ℕ) (i : Fin p) :=
  if inside (r*(4*M/p)) (rows i).length then (rows i).length else 0

theorem Bad.noWide (h : Bad rows k M) (test : Wide rows M) : False := by
  obtain ⟨B,r,pr,big,fit⟩ := test
  obtain ⟨le,v,loss,fee,_⟩ := h.select B pr
  exact (third h.pos le loss fee fit).not_ge big

theorem Bad.light (h : Bad rows k M) (pr : 0 < r) :
    1000*(∑ i, window rows M r i) < 333*M := by
  by_contra! big
  let B := univ.filter fun i => inside (r*(4*M/p)) (rows i).length
  have hit (i) (m : i ∈ B) := (mem_filter.mp m).2
  have eq : bandMass rows M r B = p*∑ i, window rows M r i := by
    unfold bandMass window B
    rw [← sum_filter]
    exact congrArg (p*·) (sum_congr rfl fun i hi => min_eq_right (hit i hi).2)
  apply h.noWide
  refine ⟨B,r,pr,?_,?_⟩
  · rw [eq]
    nlinarith only [Nat.mul_le_mul_left p big]
  have bound (i) (m : i ∈ B) : 31*(r*M) ≤ 16*p*min (r*(4*M/p)) (rows i).length := by
    rw [min_eq_right (hit i m).2]
    nlinarith only [Nat.mul_le_mul_left r (River.floor_bound h.hp h.long),
      Nat.mul_le_mul_left p (hit i m).1]
  have z := sum_le_sum (s:=B) bound
  rw [sum_const,smul_eq_mul,← mul_sum] at z
  unfold bandMass
  nlinarith only [z]

def Three (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  ∃ (a b c : ℕ) (B : Finset (Fin p)), 0 < a ∧ 0 < b ∧ 0 < c ∧
    999*M ≤ 1000*(∑ i ∈ B, (rows i).length) ∧ ∀ i ∈ B,
    inside (a*(4*M/p)) (rows i).length ∨
    inside (b*(4*M/p)) (rows i).length ∨ inside (c*(4*M/p)) (rows i).length

theorem Bad.noThree (h : Bad rows k M) (test : Three rows M) : False := by
  obtain ⟨a,b,c,B,pa,pb,pc,big,w⟩ := test
  have cover (i) (m : i ∈ B) : (rows i).length ≤ window rows M a i + window rows M b i + window rows M c i := by
    unfold window
    rcases w i m with x|y|u
    · rw [ite_eq_left x]; omega
    · rw [ite_eq_left y]; omega
    rw [ite_eq_left u]; omega
  have total := sum_le_sum (s:=B) cover
  rw [sum_add_distrib,sum_add_distrib] at total
  have small {r : ℕ} (pr : 0 < r) : 1000*(∑ i ∈ B, window rows M r i) < 333*M :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ B))) (h.light pr)
  have := small pa
  have := small pb
  have := small pc
  omega

end OnlineReachabilityPreservers.Mulberry
