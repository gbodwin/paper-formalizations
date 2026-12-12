import OnlineReachabilityPreservers.HalfSixAvoidanceSample

/-! Sample entire groups of pieces, charging an incidence once per
other group that can cause a conflict. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
variable {A C : Type*} [Fintype C] [DecidableEq C] {r : ℕ}

theorem count_hits (hr : 0<r) (U : Finset A) (key : A → C) :
    r * (∑ f : C → Fin r, (U.filter fun x => f (key x) = ⟨0,hr⟩).card) =
      U.card * Fintype.card (C → Fin r) := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ _x ∈ U, Fintype.card (C → Fin r) := sum_congr rfl fun x _ => by
      simpa using IncidenceSample.fiber hr {key x}
    _ = _ := by simp

theorem count_pair (hr : 0<r) (x y : C) (diff : x≠y) :
    r^2 * (∑ f : C → Fin r, if f x = ⟨0,hr⟩ ∧ f y = ⟨0,hr⟩ then 1 else 0 : ℕ) =
      Fintype.card (C → Fin r) := by
  simpa [card_insert_of_notMem,diff] using IncidenceSample.fiber hr {x,y}

def survives (hr : 0<r) (x : C) (bad : Finset C) (f : C → Fin r) : Prop :=
  f x = ⟨0,hr⟩ ∧ ∀ y ∈ bad, f y ≠ ⟨0,hr⟩

open scoped Classical in
theorem count_survival (hr : 0<r) (x : C) (bad : Finset C) (apart : x ∉ bad) :
    r*Fintype.card (C → Fin r) ≤
      r^2*(∑ f : C → Fin r, if survives hr x bad f then 1 else 0 : ℕ) +
      bad.card * Fintype.card (C → Fin r) := by
  let z : Fin r := ⟨0,hr⟩
  let pair (f : C → Fin r) (y : C) := if f x = z ∧ f y = z then 1 else 0
  have each (f : C → Fin r) : (if f x = z then 1 else 0) ≤
      (if survives hr x bad f then 1 else 0) + ∑ y ∈ bad, pair f y := by
    split
    · rename_i selected
      by_cases h : survives hr x bad f
      · simp [h]
      have someHit : ∃ y ∈ bad, f y = z := by
        by_contra! no
        exact h ⟨selected,no⟩
      obtain ⟨y,hy,eq⟩ := someHit
      have pay := single_le_sum (f := pair f) (fun _ _ => Nat.zero_le _) hy
      have : pair f y = 1 := by simp [pair,selected,eq]
      omega
    exact Nat.zero_le _
  have hits : r * (∑ f : C → Fin r, if f x = z then 1 else 0 : ℕ) =
      Fintype.card (C → Fin r) := by simpa [z] using IncidenceSample.fiber hr {x}
  have loss : r^2*(∑ f, ∑ y ∈ bad, pair f y) = bad.card*Fintype.card (C → Fin r) := by
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ _y ∈ bad, Fintype.card (C → Fin r) := sum_congr rfl fun y hy =>
        count_pair hr x y (fun e => apart (e.symm ▸ hy))
      _ = _ := by simp
  have total := Nat.mul_le_mul_left (r^2) (sum_le_sum (s := univ) fun f _ => each f)
  rw [sum_add_distrib,mul_add,loss,pow_two, mul_assoc,hits] at total
  simpa only [pow_two] using total

end OnlineReachabilityPreservers.BlockSample
