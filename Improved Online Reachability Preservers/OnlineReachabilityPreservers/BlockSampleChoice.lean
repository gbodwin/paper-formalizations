import OnlineReachabilityPreservers.BlockSampleFibers

/-! Pay for the number of activated slots at the same time as losses. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
open scoped Classical
variable {A J C : Type*} [Fintype C] [DecidableEq C] [Fintype J] {r W : ℕ}

theorem expected_keep (hr : 0<r) (U : Finset A) (key : A → C) (bad : A → Finset C)
    (apart : ∀ a ∈ U, key a ∉ bad a) (few : 2*(∑ a ∈ U, (bad a).card) ≤ r*U.card) :
    U.card*Fintype.card (C → Fin r) ≤
      2*r*∑ f : C → Fin r, (U.filter fun a => survives hr (key a) (bad a) f).card := by
  let N := Fintype.card (C → Fin r)
  have bound := sum_le_sum (s := U) fun a ha => count_survival hr (key a) (bad a) (apart a ha)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← sum_mul,sum_comm] at bound
  apply Nat.le_of_mul_le_mul_left _ hr
  conv_rhs =>
    arg 2
    arg 2
    arg 2
    ext f
    rw [card_eq_sum_ones,sum_filter]
  nlinarith only [bound,Nat.mul_le_mul_right N few]

theorem choose_groups (hr : 0<r) (U : Finset A) (piece : A → J) (key : J → C)
    (bad : A → Finset C) (apart : ∀ a ∈ U, key (piece a) ∉ bad a)
    (few : 2*(∑ a ∈ U, (bad a).card) ≤ r*U.card)
    (room : Fintype.card J * W ≤ 3*U.card) :
    ∃ S : Finset C, U.card + r*((univ.filter fun j => key j ∈ S).card*W) ≤
      8*r*(U.filter fun a => key (piece a) ∈ S ∧ Disjoint S (bad a)).card := by
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let N := Fintype.card (C → Fin r)
  let z : Fin r := ⟨0,hr⟩
  let S (f : C → Fin r) := univ.filter fun x => f x = z
  let H (f : C → Fin r) := (U.filter fun a => survives hr (key (piece a)) (bad a) f).card
  let B (f : C → Fin r) := (univ.filter fun j => f (key j) = z).card
  have slots : r * (∑ f, B f) = Fintype.card J * N := by
    simpa [B,z,N] using count_hits hr univ key
  have cells : U.card*N ≤ 2*r*∑ f, H f := expected_keep hr U (key ∘ piece) bad apart few
  by_contra! h
  have each (f : C → Fin r) : 8*r*H f < U.card + r*(B f*W) := by
    have eq (a : A) : Disjoint (S f) (bad a) ↔ ∀ y ∈ bad a, f y ≠ z := by
      rw [disjoint_comm,disjoint_left]
      simp [S]
    have he : H f = (U.filter fun a => key (piece a) ∈ S f ∧ Disjoint (S f) (bad a)).card := by
      unfold H
      congr 1
      ext a
      rw [mem_filter,mem_filter]
      simp only [mem_filter,eq,S,mem_univ,true_and,survives,z]
    have be : B f = (univ.filter fun j => key j ∈ S f).card := by
      unfold B
      congr 1
      ext j
      simp [S]
    rw [he,be]
    exact h (S f)
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := C → Fin r)) fun f _ => each f
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← sum_mul] at lt
  change 8*r*(∑ f, H f) < N*U.card+r*((∑ f, B f)*W) at lt
  rw [← mul_assoc r,slots] at lt
  nlinarith only [lt,cells,Nat.mul_le_mul_right N room]

end OnlineReachabilityPreservers.BlockSample
