import Directed.FairCore
namespace Directed.Fair
open Finset
variable {X : Type}

/-- Compile a list of rational weights. The fallback is used only for
the empty input. The stored sum avoids recomputing suffix totals. -/
def build (w : X → ℚ) (x : X) : List X → ℚ × Code X
  | [] => (0,.emit x)
  | a::l =>
    let t := build w x l
    (w a+t.1,if t.1=0 then .emit a else .fork (w a/(w a+t.1)) (.emit a) t.2)

theorem build_spec (w : X → ℚ) (x : X) (nn : ∀ j, 0 ≤ w j) (l : List X) :
    let t := build w x l
    0 ≤ t.1 ∧ t.2.ok ∧ t.2.depth ≤ l.length ∧
      ∀ f : X → ℝ, (t.1:ℝ)*t.2.val f = (l.map (fun i => (w i:ℝ)*f i)).sum := by
  induction l with
  | nil => simp [build,Code.ok,Code.depth]
  | cons a l ih =>
    let t := build w x l
    obtain ⟨h,hc,hd,e⟩ := ih
    have hp := nn a
    simp only [build,List.length_cons,List.map_cons,List.sum_cons]
    change 0 ≤ w a+t.1 ∧ _
    refine ⟨add_nonneg hp h,?_⟩
    by_cases z : t.1 = 0
    · rw [ite_eq_left z]
      refine ⟨trivial,Nat.zero_le _,?_⟩
      intro f
      have g := e f
      rw [z,Rat.cast_zero,zero_mul] at g
      rw [z,add_zero,← g,add_zero]
      rfl
    · rw [ite_eq_right z]
      have ht := lt_of_le_of_ne h (Ne.symm z)
      have hs := add_pos_of_nonneg_of_pos hp ht
      refine ⟨⟨div_nonneg hp hs.le,(div_le_one hs).mpr (by linarith),trivial,hc⟩,?_,?_⟩
      · simp [Code.depth,hd]
      · intro f
        have nz : 0 < ((w a+t.1:ℚ):ℝ) := by exact_mod_cast hs
        rw [← e f,Code.val,Code.val,Rat.cast_div,Rat.cast_add]
        rw [Rat.cast_add] at nz
        field_simp
        ring
end Directed.Fair
