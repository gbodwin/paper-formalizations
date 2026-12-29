import Spanning.ScreenHit
import Spanning.Sparse
import Spanning.Oracle
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log

namespace Spanning.Screen
open Finset Scan Color
variable {n d L : ℕ}

abbrev Pad (n : ℕ) := Fin n ⊕ Fin (2^Nat.clog 2 n - n)
abbrev Pair (n : ℕ) := Pad n × Pad n
abbrev Sample (n d L : ℕ) := Fin L → Fin (d*4) → Pair n

def probe (I : Input n) : Pair n → Bool
  | (.inl v,.inl w) => I.adj v w
  | _ => false

def hits (I : Input n) := univ.filter fun x => probe I x = true

theorem neighbors (I : Input n) (v w : Vertex n) :
    I.adj v w = true ↔ w ∈ nb I.graph v := by
  simp only [Input.adj,decide_eq_true_eq,nb,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    rcases le_total v w with a|a
    · exact Or.inl (by simpa [key,min_eq_left a,max_eq_right a] using h)
    · exact Or.inr (by simpa [key,min_eq_right a,max_eq_left a] using h)
  · rintro (h|h)
    · rw [canonical I.simple h]
      exact h
    · rw [key_swap,canonical I.simple h]
      exact h

theorem hit_volume (I : Input n) : (hits I).card = volume I.graph := by
  have row (v : Vertex n) :
      (∑ w : Vertex n, if I.adj v w = true then 1 else (0:ℕ)) = deg I.graph v := by
    simp_rw [neighbors]
    rw [← sum_filter]
    simp
    rfl
  rw [hits,card_filter,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type,probe,volume]
  exact sum_congr rfl fun v _ => row v

theorem pad_count (n : ℕ) : Fintype.card (Pad n) = 2^Nat.clog 2 n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_sub_of_le (Nat.le_pow_clog (by decide) n)

theorem fair_sample (n d L : ℕ) :
    Fintype.card (Sample n d L) = 2^((Nat.clog 2 n+Nat.clog 2 n)*(d*4)*L) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,pad_count,
    Fintype.card_fin,Fintype.card_fin,← pow_add,← pow_mul,← pow_mul,← mul_assoc]

theorem pair_count (hn : 2 ≤ n) :
    n^2 ≤ Fintype.card (Pair n) ∧ Fintype.card (Pair n) ≤ 4*n^2 := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) n
  have b := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have p : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have h : 2^Nat.clog 2 n ≤ 2*n := by
    have u := Nat.mul_le_mul_left 2 b.le
    rwa [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel p] at u
  rw [Fintype.card_prod,pad_count,← sq]
  exact ⟨Nat.pow_le_pow_left a _,(Nat.pow_le_pow_left h 2).trans_eq (by ring)⟩

end Spanning.Screen
