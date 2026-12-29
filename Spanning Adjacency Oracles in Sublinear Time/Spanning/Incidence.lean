import Spanning.Tail

/-! Printed pp. 7–8. Bound the number of failures at an arbitrary state
reached after good exits from all the lower buckets. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {s : State V} {b : ℕ}

def active (s : State V) (b : ℕ) (x : V) : Prop := 2^b ≤ s.mass x ∧ s.mass x < 2^(b+1)

instance (s : State V) (b : ℕ) (x : V) : Decidable (s.active b x) := by
  unfold active
  infer_instance

def pool (G : Graph V) (s : State V) (b : ℕ) : Graph V :=
  G.filter fun e => s.active b e.1 ∨ s.active b e.2

theorem success_subset (G : Graph V) (s : State V) (b : ℕ) :
    successes G s b ⊆ pool G s b := by
  intro e he
  obtain ⟨hg,_,lo,hi⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hg,?_⟩
  unfold smaller at lo hi
  unfold active
  omega

def row (s : State V) (b : ℕ) (x : V) : Graph V :=
  if s.mass x < 2^(b+1) then (s.block x).image (fun y => (x,y)) else ∅

theorem internal_count (s : State V) (b : ℕ) :
    (univ.biUnion (s.row b)).card ≤ Fintype.card V * 2^(b+1) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro x _
  unfold row
  split
  · exact le_trans card_image_le (Nat.le_of_lt (by assumption : s.mass x < 2^(b+1)))
  · simp

def Past (G : Graph V) (s : State V) (b M : ℕ) (exit : ℕ → State V) : Prop :=
  ∀ i < b, Later (2^(i+1)) (exit i) s ∧ (successes G (exit i) i).card ≤ M

theorem failures {M : ℕ} {exit : ℕ → State V} (past : Past G s b M exit) :
    (pool G s b \ successes G s b).card ≤ Fintype.card V * 2^(b+1) + b*M := by
  let below := (range b).biUnion (fun i => successes G (exit i) i)
  have bound : below.card ≤ b*M := by
    simpa only [card_range] using card_biUnion_le_card_mul (range b)
      (fun i => successes G (exit i) i) M (fun i hi => (past i (mem_range.mp hi)).2)
  apply le_trans _ (Nat.add_le_add (s.internal_count b) bound)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hp,miss⟩ := mem_sdiff.mp he
  obtain ⟨hg,hx⟩ := mem_filter.mp hp
  unfold active at hx
  by_cases same : s.label e.1 = s.label e.2
  · apply mem_union_left
    have eq := mass_eq same
    have hi : s.mass e.1 < 2^(b+1) := by omega
    refine mem_biUnion.mpr ⟨e.1,mem_univ _,?_⟩
    rw [row,ite_eq_left hi]
    exact mem_image.mpr ⟨e.2,mem_block.mpr same.symm,rfl⟩
  · apply mem_union_right
    have low : s.smaller e < 2^b := by
      by_contra! high
      exact miss (mem_filter.mpr ⟨hg,same,high,by unfold smaller; omega⟩)
    have pos : 0 < s.smaller e := lt_min (mass_pos _ _) (mass_pos _ _)
    obtain ⟨i,ib,lo,hi⟩ := scale_exists pos low
    have l := (past i ib).1
    refine mem_biUnion.mpr ⟨i,mem_range.mpr ib,mem_filter.mpr ⟨hg,
      fun eq => same (l.coarse eq),?_⟩⟩
    rw [l.scale e hi]
    exact ⟨lo,hi⟩

/-- A single failure streak at a state above the allowance has probability at most 2^(-j).
M is the rounded exit allowance. R can be chosen as ceil(L/ε). -/
theorem bad_streak {M R : ℕ} {exit : ℕ → State V} (past : Past G s b M exit)
    (small : b*M ≤ Fintype.card V) (rpos : 0 < R)
    (scale : Fintype.card V ≤ R*(M+1)) (bad : M < (successes G s b).card) (j : ℕ) :
    let d := (2^(b+1)+1)*R
    2^j * (misses (pool G s b) (successes G s b) (d*j)).card ≤
      (tapes (pool G s b) (d*j)).card := by
  intro d
  apply uniform_miss_bound (success_subset _ _ _) (Nat.mul_pos (Nat.succ_pos _) rpos)
  have grow := le_trans scale (Nat.mul_le_mul_left R bad)
  calc
    _ ≤ Fintype.card V * 2^(b+1) + b*M := failures past
    _ ≤ Fintype.card V * 2^(b+1) + Fintype.card V := Nat.add_le_add_left small _
    _ = (2^(b+1)+1) * Fintype.card V := by ring
    _ ≤ (2^(b+1)+1) * (R*(successes G s b).card) := Nat.mul_le_mul_left _ grow
    _ = _ := (Nat.mul_assoc _ _ _).symm

end Spanning.State
