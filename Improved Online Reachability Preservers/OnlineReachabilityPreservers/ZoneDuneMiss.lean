import OnlineReachabilityPreservers.HalfSixAvoidanceSample

/-! Exact finite counts for avoiding a prescribed set, with a uniform bound on the expected number of missed incidences. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

theorem miss (pos : 0 < r) (S : Finset α) :
    r^S.card * (∑ f : α → Fin r, if ∀ x ∈ S, f x ≠ ⟨0,pos⟩ then 1 else 0 : ℕ) =
      (r-1)^S.card * Fintype.card (α → Fin r) := by
  let g (x : α) : Finset (Fin r) := if x ∈ S then univ.erase ⟨0,pos⟩ else univ
  have eq : (univ.filter fun f : α → Fin r => ∀ x ∈ S, f x ≠ ⟨0,pos⟩) =
      Fintype.piFinset g := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [g,hi,h]
    intro h i hi
    simpa [g,hi] using h i
  have pow (v : ℕ) : v^S.card = ∏ x : α, if x ∈ S then v else 1 := by
    rw [← prod_filter]
    simp
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Fintype.card_piFinset,
    pow r,pow (r-1),Fintype.card_fun,Fintype.card_fin,
    show r^Fintype.card α = ∏ _x : α, r by simp,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [g,hi,card_erase_of_mem,mul_comm]

theorem peak (d : ℕ) : 25*d*4^d ≤ 41*5^d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases small : d ≤ 4
    · interval_cases d <;> decide
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    calc
      _ = (25*(d+1)*4)*4^d := by rw [Nat.succ_eq_add_one, pow_succ];ring
      _ ≤ (5*(25*d))*4^d := Nat.mul_le_mul_right _ (by omega)
      _ = 5*(25*d*4^d) := by ring
      _ ≤ 5*(41*5^d) := Nat.mul_le_mul_left 5 (ih d (by omega))
      _ = _ := by rw [pow_succ];ring

theorem missed_five (S : Finset α) :
    25*S.card * (∑ f : α → Fin 5, if ∀ x ∈ S, f x ≠ 0 then 1 else 0 : ℕ) ≤
      41 * Fintype.card (α → Fin 5) := by
  have h := miss (r := 5) (by decide) S
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5^S.card)
  rw [show (⟨0,by decide⟩ : Fin 5) = 0 by rfl] at h
  rw [mul_left_comm, h, ← mul_assoc, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (peak S.card)).trans_eq (by ring)

theorem missed_hundred (S : Finset α) (size : S.card = 1000) :
    10000 * (∑ f : α → Fin 100, if ∀ x ∈ S, f x ≠ 0 then 1 else 0 : ℕ) ≤
      Fintype.card (α → Fin 100) := by
  have h := miss (r := 100) (by decide) S
  rw [show (⟨0,by decide⟩ : Fin 100) = 0 by rfl,size] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^1000)
  rw [mul_left_comm,h,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

theorem reserved (pos : 0 < r) (weight : α → ℕ) :
    r * (∑ f : α → Fin r, ∑ i, if f i = ⟨0,pos⟩ then weight i else 0) =
      (∑ i, weight i) * Fintype.card (α → Fin r) := by
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h := IncidenceSample.fiber pos ({i} : Finset α)
  simp only [card_singleton,pow_one,mem_singleton,forall_eq] at h
  rw [← h,mul_left_comm];congr 1;rw [mul_sum]
  simp

end OnlineReachabilityPreservers.Detour.Dune
