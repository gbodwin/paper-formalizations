import Spanning.Epsilon
import Spanning.Stages
import Spanning.Cost

/-! Printed pp. 10–11. G is always the sampling graph. H is the residual
graph after excluding prior YES answers. Use t for the number of prior rounds. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
  {G H : Graph V} {t L M R j fuel : ℕ} {z : RunState V}

structure Residual (G H : Graph V) (t : ℕ) : Prop where
  sub : H ⊆ G
  lost : (G \ H).card ≤ t*(2*Fintype.card V)

theorem Residual.inc (h : Residual G H t) (A : Graph V)
    (small : A.card ≤ 2*Fintype.card V) : Residual G (H \ A) (t+1) := by
  refine ⟨Subset.trans sdiff_subset h.sub,?_⟩
  have sub : G \ (H \ A) ⊆ (G \ H) ∪ A := by
    intro e he
    by_cases ha : e ∈ A
    · exact mem_union_right _ ha
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun x =>
        (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨x,ha⟩)⟩)
  rw [Nat.succ_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add h.lost small))

theorem inc_sub (h : Residual G H t) (z : RunState V) :
    successes H z.cur z.b ⊆ pool G z.cur z.b := by
  intro e he
  obtain ⟨a,b⟩ := mem_filter.mp (success_subset H z.cur z.b he)
  exact mem_filter.mpr ⟨h.sub a,b⟩

theorem dilution (h : Residual G H t) (v : Valid H M L fuel z) (p : Parameters V L M R) :
    (pool G z.cur z.b \ successes H z.cur z.b).card ≤
      (2^(z.b+1)+1)*(t+1)*Fintype.card V := by
  have sub : pool G z.cur z.b \ successes H z.cur z.b ⊆
      (pool H z.cur z.b \ successes H z.cur z.b) ∪ (G \ H) := by
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    obtain ⟨g,i⟩ := mem_filter.mp a
    by_cases hh : e ∈ H
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hh,i⟩,b⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨g,hh⟩)
  apply le_trans (card_le_card sub)
  apply le_trans (card_union_le _ _)
  have small := (Nat.mul_le_mul_right M v.index).trans p.small
  apply le_trans (Nat.add_le_add (failures v.past) h.lost)
  have pow : 2 ≤ 2^(z.b+1) := by rw [pow_succ]; have := Nat.two_pow_pos z.b; omega
  have extra := Nat.mul_le_mul_left t (Nat.mul_le_mul_right (Fintype.card V) pow)
  apply le_trans (Nat.add_le_add (Nat.add_le_add_left small _) extra)
  calc
    _ ≤ _ + t*Fintype.card V := Nat.le_add_right _ _
    _ = _ := by ring

def spoiled (G H : Graph V) (M Q j : ℕ) (z : RunState V) :=
  if M < (successes H z.cur z.b).card then
    misses (pool G z.cur z.b) (successes H z.cur z.b) (lengthAt Q j z.b)
  else ∅

theorem dilute_bound (h : Residual G H t) (v : Valid H M L fuel z) (p : Parameters V L M R) (j : ℕ) :
    let Q := (t+1)*R
    2^j * (spoiled G H M Q j z).card ≤ (tapes (pool G z.cur z.b) (lengthAt Q j z.b)).card := by
  intro Q
  unfold spoiled
  split
  · rename_i bad
    have r : 0 < Q := Nat.mul_pos (Nat.succ_pos _) p.rpos
    apply uniform_miss_bound (inc_sub h z) (Nat.mul_pos (Nat.succ_pos _) r)
    have a := p.scale.trans (Nat.mul_le_mul_left R bad)
    apply le_trans (dilution h v p)
    apply le_trans (Nat.mul_le_mul_left _ a)
    unfold Q
    exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)
  · simp

end Spanning.State
