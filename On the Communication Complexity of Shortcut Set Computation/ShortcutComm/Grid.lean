import ShortcutComm.Bridge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

/-! A rectangular-box realization of the layered convex-direction
construction underlying [9, Corollaries 41–42]. There are d+1 spatial
coordinates. The last coordinate of each direction is its squared norm.
Only the total volume of the box enters the counting argument. -/

namespace ShortcutComm.Grid
open Finset
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℕ
abbrev Directions (d r : ℕ) := Fin d → Fin r
abbrev Starts (d L r : ℕ) := (Fin d → Fin (L*r)) × Fin (L*r^2)
abbrev Id (d L r : ℕ) := Starts d L r × Directions d r
abbrev Raw (d : ℕ) := ℕ × Vec d × ℕ
abbrev Box (d L r : ℕ) := Fin (L+1) × (Fin d → Fin (2*(L*r))) × Fin ((d+1)*(L*r^2))

variable {d L r n : ℕ}

def norm (v : Directions d r) : ℕ := ∑ j, (v j).val^2

def line (a : Id d L r) (i : ℕ) : Raw d :=
  (i, fun j => (a.1.1 j).val + i * (a.2 j).val, a.1.2.val + i * norm a.2)

def project (b : Box d L r) : Raw d := (b.1.val,fun j => (b.2.1 j).val,b.2.2.val)

theorem norm_le (v : Directions d r) : norm v ≤ d * r^2 := by
  have h := sum_le_sum (s := univ) fun j _ => Nat.pow_le_pow_left (v j).isLt.le 2
  simpa [norm] using h

theorem fits (a : Id d L r) (i : ℕ) (hi : i ≤ L) :
    ∃ b : Box d L r, project b = line a i := by
  have h1 (j : Fin d) : (a.1.1 j).val + i * (a.2 j).val < 2 * (L * r) := by
    rw [Nat.two_mul]
    exact Nat.add_lt_add_of_lt_of_le (a.1.1 j).isLt (Nat.mul_le_mul hi (a.2 j).isLt.le)
  have h2 : a.1.2.val + i * norm a.2 < (d+1) * (L*r^2) := by
    have h := Nat.mul_le_mul hi (norm_le a.2)
    rw [Nat.succ_mul, Nat.add_comm (d * (L*r^2))]
    rw [Nat.mul_left_comm] at h
    exact Nat.add_lt_add_of_lt_of_le a.1.2.isLt h
  exact ⟨(⟨i,by omega⟩,fun j => ⟨_,h1 j⟩,⟨_,h2⟩),rfl⟩

def volume (d L r : ℕ) := (L+1) * ((2*(L*r))^d * ((d+1)*(L*r^2)))

theorem box_size (d L r : ℕ) : Fintype.card (Box d L r) = volume d L r := by
  simp [Box,volume]

theorem path_count (d L r : ℕ) : Fintype.card (Id d L r) = (L*r^2)^(d+1) := by
  simp only [Id,Starts,Directions,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin]
  rw [pow_succ, mul_right_comm,← mul_pow]
  congr 2
  ring

/-- Unused vertex IDs are isolated. Only points in the selected box are
ever queried by the geometric proof. -/
structure Layout (d L r n : ℕ) where
  place : Id d L r → ℕ → Fin n
  read : Fin n → Raw d
  good : ∀ a i, i ≤ L → read (place a i) = line a i

theorem layout (hv : volume d L r ≤ n) : Nonempty (Layout d L r n) := by
  have hc : Fintype.card (Box d L r) ≤ Fintype.card (Fin n) := by
    rw [box_size,Fintype.card_fin]; exact hv
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let read := Function.extend f (project (d := d) (L := L) (r := r)) (fun _ => (0,fun _ => 0,0))
  let place (a : Id d L r) (i : ℕ) := f (fits a (min i L) (Nat.min_le_right i _)).choose
  refine ⟨⟨place,read,?_⟩⟩
  intro a i hi
  dsimp only [place,read]
  rw [Function.Injective.extend_apply f.injective,(fits a (min i L) (Nat.min_le_right i L)).choose_spec,Nat.min_eq_left hi]

theorem layer_eq {a b : Id d L r} {i j : ℕ} (he : line a i = line b j) : i = j :=
  congrArg Prod.fst he

theorem same_start {a b : Id d L r} {i : ℕ} (he : line a i = line b i)
    (hd : a.2 = b.2) : a = b := by
  obtain ⟨_,he'⟩ := Prod.mk.inj he
  obtain ⟨hv,hh⟩ := Prod.mk.inj he'
  apply Prod.ext _ hd
  apply Prod.ext
  · funext j
    apply Fin.ext
    have h : (a.1.1 j).val + i * (a.2 j).val =
        (b.1.1 j).val + i * (b.2 j).val := congrFun hv j
    rw [hd] at h
    exact Nat.add_right_cancel h
  · apply Fin.ext
    rw [hd] at hh
    exact Nat.add_right_cancel hh

end
end ShortcutComm.Grid
