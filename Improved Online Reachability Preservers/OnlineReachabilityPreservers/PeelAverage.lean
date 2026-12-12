import OnlineReachabilityPreservers.SplitBridgeSample

/-! Simultaneously color the surviving incidences. A single exceptional set
meets all monochromatic certificates, regardless of their color. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {r d : ℕ}
private theorem fiber (c : Fin r) (s : Finset α) :
    r^s.card * (∑ f : α → Fin r, if ∀ x ∈ s, f x = c then 1 else 0 : ℕ) =
      Fintype.card (α → Fin r) := by
  let g (x : α) : Finset (Fin r) := if x ∈ s then {c} else univ
  have eq : (univ.filter fun f : α → Fin r => ∀ x ∈ s, f x = c) =
      Fintype.piFinset g := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [g,hi,h]
    intro h i hi
    simpa [g,hi] using h i
  have h : (∏ x, (g x).card) * r^s.card = ∏ _x : α, r := by
    have extra : r^s.card = ∏ x : α, if x ∈ s then r else 1 := by
      rw [← prod_filter]
      simp
    rw [extra,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [g,hi]
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Fintype.card_piFinset,mul_comm,h]
  simp

def Bad (E : Finset (Finset α)) (f : α → Fin r) (c : Fin r) :=
  E.filter fun e => ∀ x ∈ e, f x = c

private theorem bad_sum (E : Finset (Finset α)) (pos : 0 < r) (c : Fin r) (d : ℕ) :
    r^(d+1)*(∑ f : α → Fin r, (Bad E f c).card) ≤
      (∑ e ∈ E, r^(d+1-e.card))*Fintype.card (α → Fin r) := by
  simp only [Bad,card_eq_sum_ones,sum_filter]
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← card_eq_sum_ones,← fiber c e,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))

theorem color_average (E : Finset (Finset α)) (pos : 0 < r) {M : ℕ}
    (few : 2*(∑ e ∈ E, r^(d+1-e.card)) ≤ r^d*M) :
    ∃ f : α → Fin r, 2*(∑ c, (Bad E f c).card) ≤ M := by
  let N := Fintype.card (α → Fin r)
  let W := ∑ e ∈ E, r^(d+1-e.card)
  have total := sum_le_sum (s := univ) (fun c _ => bad_sum E pos c d)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_comm] at total
  change r^(d+1)*_ ≤ r*(W*N) at total
  have bound : 2*(∑ f : α → Fin r, ∑ c, (Bad E f c).card) ≤ N*M := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (d+1))
    calc
      _ = 2*(r^(d+1)*(∑ f : α → Fin r, ∑ c, (Bad E f c).card)) := by ring
      _ ≤ 2*(r*(W*N)) := Nat.mul_le_mul_left _ total
      _ = r*N*(2*W) := by ring
      _ ≤ r*N*(r^d*M) := Nat.mul_le_mul_left _ few
      _ = _ := by ring
  let _ : Nonempty (Fin r) := ⟨⟨0,pos⟩⟩
  by_contra! no
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := α → Fin r)) (fun f _ => no f)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at lt
  exact lt.not_ge bound

theorem color_exceptions (E : Finset (Finset α)) (pos : 0 < r) {M : ℕ}
    (large : ∀ e ∈ E, e.Nonempty) (few : 2*(∑ e ∈ E, r^(d+1-e.card)) ≤ r^d*M) :
    ∃ (f : α → Fin r) (D : Finset α), 2*D.card ≤ M ∧
      ∀ e ∈ E, ∀ c, (∀ x ∈ e, f x = c) → ∃ x ∈ e, x ∈ D := by
  obtain ⟨f,bound⟩ := color_average E pos few
  have nonempty (c : Fin r) (e : Bad E f c) : e.val.Nonempty :=
    large _ (mem_filter.mp e.property).1
  choose pick on using nonempty
  let S (c : Fin r) := univ.image (pick c)
  refine ⟨f,univ.biUnion S,?_,?_⟩
  · refine le_trans (Nat.mul_le_mul_left 2 (card_biUnion_le.trans ?_)) bound
    exact sum_le_sum fun c _ => card_image_le.trans (by simp)
  intro e he c same
  let a : Bad E f c := ⟨e,mem_filter.mpr ⟨he,same⟩⟩
  exact ⟨pick c a,on c a,mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem _ (mem_univ a)⟩⟩

end OnlineReachabilityPreservers.Peel
