import PackExtract
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

/-- Scaled sum of truncated volumes. -/
def wealth : Nat → Nat → Nat
  | 0, x => min x 1
  | j+1, x => 2*wealth j x + min x (2^(j+1))

theorem ceilingW (h m : Nat) : wealth h m ≤ (h+1)*2^h := by
  induction h with
  | zero => simp [wealth]; omega
  | succ j ih =>
    rw [wealth,Nat.pow_succ,Nat.succ_mul (j+1),← Nat.mul_assoc]
    omega

theorem rising (h : Nat) {m n : Nat} (le : m ≤ n) : wealth h m ≤ wealth h n := by
  induction h with
  | zero => simp [wealth]; omega
  | succ j ih => rw [wealth,wealth]; omega

theorem coeff {m : Nat} (a : 2*m ≤ 2^h) :
    ∃ c, 2^h ≤ 4*c*m + (if m=0 then 2^h else 0) ∧
      ∀ n, m≤n → wealth h m + c*min m (n-m) ≤ wealth h n := by
  by_cases z : m=0
  · exact ⟨0,by simp [z], fun n l => by simpa using rising h l⟩
  simp only [z,↓reduceIte,Nat.add_zero]
  induction h with
  | zero => simp at a; omega
  | succ j ih =>
    by_cases b : 2*m ≤ 2^j
    · obtain ⟨c,u,t⟩ := ih b
      refine ⟨2*c,?_,?_⟩
      · rw [Nat.pow_succ,show 4*(2*c)*m=2*(4*c*m) by ac_rfl]; omega
      intro n l
      have := t n l
      rw [wealth,wealth,Nat.mul_assoc 2 c]; omega
    refine ⟨1,?_,?_⟩
    · rw [Nat.pow_succ]; omega
    intro n l
    have := rising j l
    rw [wealth,wealth]; omega

end Bridge.Clean.Hop.Packing
