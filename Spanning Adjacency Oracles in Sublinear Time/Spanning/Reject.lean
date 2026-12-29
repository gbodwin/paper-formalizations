import Spanning.Binary
import Spanning.First

namespace Spanning.Random
open Finset Sampling.Machine
variable {b m j : ℕ}

def select (m : ℕ) (w : Fin j → Block b) : Option (Block b) :=
  (inspect (fun i => decide (number b (w i) < m)) j).map w

theorem select_none {w : Fin j → Block b} : select m w = none ↔ ∀ i, w i ∉ valid b m := by
  let f := fun i => decide (number b (w i) < m)
  have y := inspect_spec f j le_rfl
  change (inspect f j).map w = none ↔ _
  cases h : inspect f j with
  | none =>
    rw [h,FirstSpec] at y
    simp only [Option.map_none, true_iff]
    exact fun i u => y i i.isLt (decide_eq_true (mem_filter.mp u).2)
  | some i =>
    rw [h,FirstSpec] at y
    have ok : w i ∈ valid b m := mem_filter.mpr ⟨mem_univ _,of_decide_eq_true y.2.1⟩
    exact ⟨by simp,fun h => (h i ok).elim⟩

theorem select_some {w : Fin j → Block b} {a : Block b} (h : select m w = some a) :
    a ∈ valid b m := by
  let f := fun i => decide (number b (w i) < m)
  have y := inspect_spec f j le_rfl
  change (inspect f j).map w = some a at h
  cases z : inspect f j with
  | none => simp [z] at h
  | some i =>
    rw [z,FirstSpec] at y
    rw [z,Option.map_some] at h
    rw [← Option.some.inj h]
    exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true y.2.1⟩

def timeout (b m j : ℕ) :=
  (univ : Finset (Fin j → Block b)).filter fun w => select m w = none

theorem timeout_bound (p : 0 < m) (j : ℕ) :
    let b := Nat.clog 2 m
    2^j * (timeout b m j).card ≤ (2^b)^j := by
  intro b
  have h : 2^b ≤ 2*m := by
    by_cases small : m = 1
    · simp [b,small]
    have a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < m by omega)
    have bp : 0 < b := Nat.clog_pos (by decide) (by omega)
    rw [show b = b-1+1 by omega,pow_succ, Nat.mul_comm 2 m]
    exact Nat.mul_le_mul_right _ a.le
  let E := (univ : Finset (Block b))
  have size : E.card = 2^b := by simp [E,Block]
  have count : (valid b m).card = m := valid_card (Nat.le_pow_clog (by decide) m)
  have diff := card_sdiff_add_card_eq_card (show valid b m ⊆ E from subset_univ _)
  have cap : (E \ valid b m).card ≤ 1*(valid b m).card := by omega
  have le := uniform_miss_bound (show valid b m ⊆ E from subset_univ _) (by decide) cap j
  have eq : timeout b m j = misses E (valid b m) j := by
    ext w
    simp [timeout,misses,tapes,E,select_none]
  rwa [one_mul,← eq,tapes_card,size] at le

end Spanning.Random
