import Hierarchy.Track
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-! A carry-free variant of the outer graph. Each step adds a digit
vector on one of two alternating axes, and its squared norm in a shared
extra coordinate. All labels get exactly the same set of starts.
The supporting functional of the paraboloid exposes each label. -/
set_option autoImplicit false
namespace Hierarchy.Thin
open Finset
noncomputable section
variable {P : Type} {h m r : ℕ}
abbrev Axis (h : ℕ) := Fin h
abbrev Box (h a b : ℕ) := (Axis h → Fin a) × Fin b
abbrev Space (h : ℕ) := (Axis h → ℤ) × ℤ
abbrev Seed (h m : ℕ) := Box h m (m^2)
abbrev Field (h m r : ℕ) := Box h ((r+1)*m) ((r+1)*(h+1)*m^2)
abbrev Label (h m : ℕ) := Fin h → Fin m

def castBox {a b : ℕ} (x : Box h a b) : Space h :=
  (fun j => (x.1 j).val, x.2.val)

theorem cast_inj {a b : ℕ} : Function.Injective (castBox (h := h) (a := a) (b := b)) := by
  intro x y e
  apply Prod.ext
  · funext j
    apply Fin.ext
    have hj : ((x.1 j).val : ℤ) = (y.1 j).val := congrFun (congrArg Prod.fst e) j
    omega
  · apply Fin.ext
    have hj : (x.2.val : ℤ) = y.2.val := congrArg Prod.snd e
    omega

def lift (v : Axis h → ℤ) : Space h := (v, ∑ j, v j ^ 2)
def support (w : Axis h → ℤ) (z : Space h) := (∑ j, 2 * w j * z.1 j) - z.2

theorem supp_add (w : Axis h → ℤ) (x y : Space h) :
    support w (x+y) = support w x + support w y := by
  simp [support, mul_add, sum_add_distrib]; ring

theorem strict (v w : Axis h → ℤ) (ne : v ≠ w) :
    support w (lift v) < support w (lift w) := by
  unfold support lift
  simp only [← sum_sub_distrib]
  apply sum_lt_sum
  · intro j _
    nlinarith [sq_nonneg (v j - w j)]
  · obtain ⟨j,hj⟩ : ∃ j, v j ≠ w j := by
      by_contra! H; exact ne (funext H)
    exact ⟨j, mem_univ _, by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj)]⟩

structure Encoding (P : Type) (h m : ℕ) where
  axis : Fin h → Bool
  digit : Bool → P → Label h m
variable (enc : Encoding P h m)

def vec (f : Bool → P) (j : Axis h) := ((enc.digit (enc.axis j) (f (enc.axis j)) j).val : ℤ)
def dir (enc : Encoding P h m) (a : P) (b : Bool) (j : Axis h) : ℤ :=
  if enc.axis j = b then (enc.digit b a j).val else 0
def shift (a : P) (i : ℕ) := lift (dir enc a (side i))

theorem maximal (f : Bool → P) (a : P) (i : ℕ)
    (ne : dir enc a (side i) ≠ dir enc (f (side i)) (side i)) :
    support (vec enc f) (shift enc a i) < support (vec enc f) (shift enc (f (side i)) i) := by
  let w := dir enc (f (side i)) (side i)
  have eq : ∀ a, support (vec enc f) (shift enc a i) = support w (shift enc a i) := by
    intro b
    unfold support
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases e : enc.axis j = side i <;> simp [vec, shift, lift, dir, w, e]
  rw [eq,eq]
  exact strict _ _ ne

def path (s : Seed h m) (f : Bool → P) : ℕ → Space h
  | 0 => castBox s
  | i+1 => path s f i + shift enc (f (side i)) i

theorem path_inj (f : Bool → P) (i : ℕ) : Function.Injective (fun s => path enc s f i) := by
  induction i with
  | zero => exact cast_inj
  | succ i ih =>
    intro s t e
    simp only [path, add_left_inj] at e
    exact ih e

theorem dir_bound (a : P) (b : Bool) (j : Axis h) :
    0 ≤ dir enc a b j ∧ dir enc a b j ≤ (m : ℤ) := by
  unfold dir; split <;> omega

theorem norm_bound (a : P) (i : ℕ) :
    0 ≤ (shift enc a i).2 ∧ (shift enc a i).2 ≤ (((h : ℤ)+1)*m^2) := by
  simp only [shift, lift]
  constructor
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · calc
      _ ≤ ∑ _j : Axis h, (m : ℤ)^2 := by
        apply sum_le_sum
        intro j _
        obtain ⟨l,u⟩ := dir_bound enc a (side i) j
        exact pow_le_pow_left₀ l u _
      _ ≤ _ := by
        simp [Axis]
        nlinarith [sq_nonneg (m : ℤ)]

theorem path_bound (s : Seed h m) (f : Bool → P) (i : ℕ) :
    (∀ j, 0 ≤ (path enc s f i).1 j ∧ (path enc s f i).1 j < (i+1 : ℤ)*m) ∧
    (0 ≤ (path enc s f i).2 ∧ (path enc s f i).2 < (i+1 : ℤ)*(h+1)*m^2) := by
  induction i with
  | zero =>
    simp only [path, castBox, Nat.cast_zero, zero_add, one_mul]
    refine ⟨fun j => ⟨by omega, by omega⟩, by omega, ?_⟩
    have he : (s.2.val : ℤ) < (m : ℤ)^2 := by exact_mod_cast s.2.isLt
    nlinarith [show 0 ≤ (h : ℤ)*m^2 by positivity]
  | succ i ih =>
    obtain ⟨x,y⟩ := ih
    rw [path]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_succ]
    constructor
    · intro j
      have hb : 0 ≤ (shift enc (f (side i)) i).1 j ∧
        (shift enc (f (side i)) i).1 j ≤ (m : ℤ) := dir_bound enc (f (side i)) (side i) j
      have := x j
      constructor <;> linarith
    · have := norm_bound enc (f (side i)) i
      constructor <;> linarith
end
end Hierarchy.Thin

