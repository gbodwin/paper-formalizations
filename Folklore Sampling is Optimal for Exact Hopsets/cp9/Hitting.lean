import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BH.Sample
open Finset

theorem block (n l b : ℕ) (hb : 0 < b) (h : n ≤ b*l) :
    2*(n-l)^b ≤ n^b := by
  by_cases hl : n ≤ l
  · rw [Nat.sub_eq_zero_of_le hl,zero_pow hb.ne',mul_zero]
    exact Nat.zero_le _
  let a := n-l
  have h₁ : n = a+l := by unfold a; omega
  have aux (m : ℕ) : a^m * (a+m*l) ≤ a*n^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ]
      calc
        _ ≤ a^m * (a+m*l) * n := by
          rw [h₁]
          have := Nat.zero_le (a^m*m*l*l)
          linarith only [this]
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by unfold a; omega)
  change a * (2*a^b) ≤ _
  linarith only [aux b,Nat.mul_le_mul_left (a^b) (show a ≤ b*l by unfold a; omega)]

theorem union_count (n l b q r : ℕ) (hn : 0 < n) (hb : 0 < b)
    (h : n ≤ b*l) (hr : r < 2^q) : r*(n-l)^(b*q) < n^(b*q) := by
  have hh := Nat.pow_le_pow_left (block n l b hb h) q
  rw [mul_pow,← pow_mul,← pow_mul] at hh
  by_cases hz : (n-l)^(b*q) = 0
  · rw [hz,mul_zero]; exact Nat.pow_pos hn
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr (by omega)) hh

variable {V I : Type} [Fintype V]

theorem sample (S : Finset I) (F : I → Finset V) (l m : ℕ)
    (large : ∀ i ∈ S, l ≤ (F i).card)
    (prob : S.card * (Fintype.card V-l)^m < (Fintype.card V)^m) :
    ∃ T : Finset V, T.card ≤ m ∧ ∀ i ∈ S, ∃ x ∈ T, x ∈ F i := by
  classical
  let miss (i : I) := univ.filter (fun f : Fin m → V => ∀ j, f j ∉ F i)
  have count (i : I) (hi : i ∈ S) : (miss i).card ≤ (Fintype.card V-l)^m := by
    let image := (univ : Finset (Fin m → ↥(F i)ᶜ)).image (fun f j => (f j).val)
    have sub : miss i ⊆ image := by
      intro f hf
      have hf' := (mem_filter.mp hf).2
      exact mem_image.mpr ⟨fun j => ⟨f j,mem_compl.mpr (hf' j)⟩,mem_univ _,rfl⟩
    apply (card_le_card sub).trans
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (large i hi) _) _
  have small : (S.biUnion miss).card < (univ : Finset (Fin m → V)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ count) prob
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨univ.image f,card_image_le.trans (by simp),?_⟩
  intro i hi
  by_contra! h
  exact hf (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,fun j => h _ (mem_image_of_mem _ (mem_univ j))⟩⟩)

end BH.Sample
#print axioms BH.Sample.sample
