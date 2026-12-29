import OccCost
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]

def limit (m : ℕ) (b : Bool) := if b then m^3 else m
def localCost (m : ℕ) := m*per m + finalCost m + 5 + (m*m*2+m*2+6+6)
def bound (m : ℕ) (b : Bool) (U : ℕ) := localCost m + limit m b * U

theorem generate_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (b : Bool) (η : ℚ) (k : ℕ) :
    let Y := generate e q U A b η k
    let m := Fintype.card V
    Y.calls ≤ limit m b ∧ Y.cost ≤ m * per m + finalCost m + 5 + Y.calls*U := by
  let m := Fintype.card V
  let c := setup e q U A b η
  unfold generate
  split
  · split
    next hk =>
      have h := run_calls c k
      have v := run_cost c k
      change (run c k).calls ≤ limit m b ∧
        (finish c (run c k)).cost+5 ≤ m * per m + finalCost m + 5 + (run c k).calls * U
      constructor
      · apply h.trans
        apply le_trans (Nat.mul_le_mul_right _ hk.le)
        change m*(if b then m*m else 1) ≤ limit m b
        cases b <;> simp [limit]
        exact le_of_eq (by ring)
      · rw [finish_cost]
        have w := v.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk.le) _)
        change (run c k).cost ≤ m * per m + (run c k).calls * U at w
        unfold m at w ⊢
        omega
    · simp only [charge,identityGraph,Nat.zero_le,zero_mul,add_zero,zero_add,true_and]
      omega
  · simp only [charge,empty,Nat.zero_le,zero_mul,add_zero,zero_add,true_and]
    omega

theorem cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (b : Bool) (a C ε : ℚ) (s : ℕ) :
    let Y := solve e q U A b a C ε s
    let m := Fintype.card V
    Y.calls ≤ limit m b ∧ Y.cost ≤ localCost m + Y.calls * U ∧ Y.cost ≤ bound m b U := by
  let w := RefineRun.tolerance A a C ε
  let k := depth b ε s
  obtain ⟨calls,h⟩ := generate_cost e q U A b w.1 k
  let Y := solve e q U A b a C ε s
  have v : Y.cost ≤ localCost (Fintype.card V) + Y.calls * U := by
    let z := generate e q U A b w.1 k
    change z.cost+(w.2+6) ≤ localCost (Fintype.card V) + z.calls*U
    have hw := tolerance_cost A a C ε
    dsimp only at hw
    unfold localCost z w at *
    omega
  exact ⟨calls,v,v.trans (Nat.add_le_add_left (Nat.mul_le_mul_right U calls) _)⟩

theorem weak_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (a C ε : ℚ) (s : ℕ) :
    let Y := solve e q U A false a C ε s
    Y.calls ≤ n ∧ Y.cost ≤ localCost n + n*U := by
  intro Y
  have sz := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have h := cost e q U A false a C ε s
  dsimp only at h
  rw [sz] at h
  exact ⟨h.1,h.2.2⟩

theorem strong_cost (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V)
    (a C ε : ℚ) (s : ℕ) :
    let Y := solve e q U A true a C ε s
    Y.calls ≤ n^3 ∧ Y.cost ≤ localCost n + n^3*U := by
  intro Y
  have sz := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have h := cost e q U A true a C ε s
  dsimp only at h
  rw [sz] at h
  exact ⟨h.1,h.2.2⟩

end GraphRegularity.Occ
