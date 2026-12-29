import Spanning.LevelMass

namespace Spanning.Levels
open Finset
variable {K A B C D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  {S : Finset A} {T : Finset C} {f : A → Option B} {g : C → Option D}
  {μ : Law K B} {ν : Law K D}

def both (a : Option B) (b : Option D) : Option (B × D) :=
  a.bind fun x => b.map fun y => (x,y)

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem both_iff {a : Option B} {b : Option D} {x : B} {y : D} :
    both a b = some (x,y) ↔ a = some x ∧ b = some y := by
  cases a <;> cases b <;> simp [both]

theorem dom_pair (u : Dominated S f μ) (v : Dominated T g ν) :
    Dominated (S ×ˢ T) (fun z => both (f z.1) (g z.2)) (μ.pair ν) := by
  rintro ⟨x,y⟩
  have e : ((S ×ˢ T).filter fun z => both (f z.1) (g z.2) = some (x,y)) =
      (S.filter fun a => f a = some x) ×ˢ (T.filter fun a => g a = some y) := by
    ext z
    simp only [mem_filter,mem_product,both_iff]
    tauto
  rw [e,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  apply le_trans (mul_le_mul (u x) (v y) (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (μ.positive _)))
  simp only [Law.pair]
  exact le_of_eq (by ring)

open Classical in
theorem dom_count (h : Dominated S f μ) (P : B → Prop) :
    (((S.filter fun a => ∃ y, f a = some y ∧ P y).card:ℕ):K) ≤ S.card*μ.prob P := by
  let E := fun y => S.filter fun x => f x = some y
  let U := univ.filter P
  have sub : (S.filter fun a => ∃ y, f a = some y ∧ P y) ⊆ U.biUnion E := by
    intro a ha
    obtain ⟨mem,y,e,p⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,p⟩,mem_filter.mpr ⟨mem,e⟩⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum fun y _ => h y)
  unfold Law.prob Law.mean U
  simp only [mul_ite,mul_one,mul_zero,sum_filter,mul_sum]
  exact le_rfl

end Spanning.Levels
