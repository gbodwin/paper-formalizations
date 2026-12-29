import Spanning.Tail
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

/-! Fair bit blocks for the integer choices in Section 2. -/
namespace Spanning.Random
open Finset

abbrev Block (b : ℕ) := Fin b → Bool

def number : (b : ℕ) → Block b → ℕ
| 0, _ => 0
| b+1, w => 2 * number b (fun i => w i.succ) + if w 0 then 1 else 0

theorem fits (b : ℕ) (w : Block b) : number b w < 2^b := by
  induction b with
  | zero => simp [number]
  | succ b ih =>
    rw [number,pow_succ]
    have a := ih (fun i => w i.succ)
    split <;> omega

theorem number_inj (b : ℕ) : Function.Injective (number b) := by
  induction b with
  | zero => exact fun _ _ _ => Subsingleton.elim .. 
  | succ b ih =>
    intro x y eq
    rw [number,number] at eq
    have z : x 0 = y 0 ∧ number b (fun i => x i.succ) = number b (fun i => y i.succ) := by
      cases a : x 0 <;> cases c : y 0 <;> simp only [a,c,Bool.false_eq_true,
        ite_false,ite_true] at eq <;> constructor <;> first | rfl | omega
    have t := ih z.2
    funext i
    cases i using Fin.cases with
    | zero => exact z.1
    | succ j => exact congrFun t j

def code (b : ℕ) (w : Block b) : Fin (2^b) := ⟨number b w,fits b w⟩

theorem code_bij (b : ℕ) : Function.Bijective (code b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h => number_inj b (congrArg Fin.val h),by simp [Block]⟩

variable {b m : ℕ}

def valid (b m : ℕ) := (univ : Finset (Block b)).filter fun w => number b w < m

theorem valid_card (le : m ≤ 2^b) : (valid b m).card = m := by
  have eq : (valid b m).image (number b) = range m := by
    ext k
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp hw).2
    · intro h
      have lt := mem_range.mp h
      obtain ⟨w,hw⟩ := (code_bij b).surjective ⟨k,lt.trans_le le⟩
      have a : number b w = k := congrArg Fin.val hw
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [a]⟩,a⟩
  rw [← card_image_of_injective _ (number_inj b),eq,card_range]

end Spanning.Random
