import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! arXiv:2404.18337v1, p. 8, Table 5, last row.
The count uses the entire integer lattice inside the real convex hull. -/
noncomputable section
namespace OptimalInner.Table5

abbrev Space := ℝ × ℝ × ℝ
abbrev Grid := ℤ × ℤ × ℤ

def axis (r : ℕ) : Set ℤ := Set.Icc 1 (r : ℤ)

def point (p : ℤ × ℤ) : Space :=
  (p.1, p.2, (p.1 : ℝ)^2 + (p.2 : ℝ)^2)

def generators (r : ℕ) : Set Space := point '' (axis r ×ˢ axis r)

def lattice (r : ℕ) : Set Grid :=
  {p | ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ convexHull ℝ (generators r)}

theorem axis_size (r : ℕ) : (axis r).ncard = r := by
  have h : axis r = (Finset.Icc (1 : ℤ) (r : ℤ) : Set ℤ) := by
    ext x
    simp [axis]
  rw [h, Set.ncard_coe_finset, Int.card_Icc]
  simp

theorem point_injective : Function.Injective point := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  simp [point] at e
  exact Prod.ext e.1 e.2.1

theorem generator_count (r : ℕ) : (generators r).ncard = r^2 := by
  rw [generators, Set.ncard_image_of_injective _ point_injective, Set.ncard_prod,
    axis_size, pow_two]

def box (r : ℕ) : Set Space :=
  Set.Icc (1 : ℝ) r ×ˢ Set.Icc (1 : ℝ) r ×ˢ Set.Icc (1 : ℝ) ((2*r^2 : ℕ) : ℝ)

theorem in_box (r : ℕ) : convexHull ℝ (generators r) ⊆ box r := by
  apply convexHull_min
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have h : (1 : ℝ) ≤ x ∧ (x : ℝ) ≤ r := by
      exact_mod_cast (show (1 : ℤ) ≤ x ∧ x ≤ (r : ℤ) from hx)
    have k : (1 : ℝ) ≤ y ∧ (y : ℝ) ≤ r := by
      exact_mod_cast (show (1 : ℤ) ≤ y ∧ y ≤ (r : ℤ) from hy)
    refine ⟨h,k,?_,?_⟩
    · change (1 : ℝ) ≤ (x : ℝ)^2 + (y : ℝ)^2
      nlinarith [h.1, sq_nonneg (y : ℝ)]
    · change (x : ℝ)^2 + (y : ℝ)^2 ≤ ((2*r^2 : ℕ) : ℝ)
      push_cast
      nlinarith [h.1,h.2,k.1,k.2]
  · exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem bounded (r : ℕ) : lattice r ⊆ axis r ×ˢ axis r ×ˢ axis (2*r^2) := by
  rintro ⟨x,y,z⟩ h
  have b := in_box r h
  change ((1 : ℝ) ≤ x ∧ (x : ℝ) ≤ r) ∧ ((1 : ℝ) ≤ y ∧ (y : ℝ) ≤ r) ∧
    (1 : ℝ) ≤ z ∧ (z : ℝ) ≤ ((2*r^2 : ℕ) : ℝ) at b
  change ((1 : ℤ) ≤ x ∧ x ≤ (r : ℤ)) ∧ ((1 : ℤ) ≤ y ∧ y ≤ (r : ℤ)) ∧
    (1 : ℤ) ≤ z ∧ z ≤ ((2*r^2 : ℕ) : ℤ)
  exact_mod_cast b

theorem box_finite (r : ℕ) : (axis r ×ˢ axis r ×ˢ axis (2*r^2)).Finite :=
  (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))

theorem upper (r : ℕ) : (lattice r).ncard ≤ 2*r^4 := by
  apply (Set.ncard_le_ncard (bounded r) (box_finite r)).trans
  rw [Set.ncard_prod, Set.ncard_prod, axis_size, axis_size]
  exact le_of_eq (by ring)

theorem column {s : Set Space} (hs : Convex ℝ s) (x y t k : ℝ)
    (ht : 0 < t) (hk : 0 ≤ k) (le : k ≤ t^2)
    (left : (x-t, y, (x-t)^2 + y^2) ∈ s)
    (right : (x+t, y, (x+t)^2 + y^2) ∈ s)
    (base : (x, y, x^2 + y^2) ∈ s) :
    (x, y, x^2 + y^2 + k) ∈ s := by
  have top : (x, y, x^2 + y^2 + t^2) ∈ s := by
    have hm := hs left right (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    convert hm using 1
    ext <;> simp <;> ring
  have pos : 0 < t^2 := pow_pos ht _
  have h := hs base top (sub_nonneg.mpr ((div_le_one pos).mpr le))
    (div_nonneg hk pos.le) (by ring)
  convert h using 1
  ext <;> simp <;> field_simp <;> ring

def witness (t : ℕ) (p : Grid) : Grid :=
  (p.1+t, p.2.1, (p.1+(t : ℤ))^2 + p.2.1^2 + p.2.2)

theorem witness_injective (t : ℕ) : Function.Injective (witness t) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  simp [witness] at e
  obtain ⟨rfl,rfl,h⟩ := e
  simp_all

theorem columns {r t : ℕ} (pos : 0 < t) (fit : 3*t ≤ r) :
    witness t '' (axis t ×ˢ axis r ×ˢ axis (t^2)) ⊆ lattice r := by
  rintro _ ⟨⟨u,y,k⟩,⟨hu,hy,hk⟩,rfl⟩
  change 1 ≤ u ∧ u ≤ (t : ℤ) at hu
  change 1 ≤ k ∧ k ≤ ((t^2 : ℕ) : ℤ) at hk
  have gen (a : ℤ) (h : 1 ≤ a ∧ a ≤ (r : ℤ)) :
      ((a : ℝ), (y : ℝ), (a : ℝ)^2 + (y : ℝ)^2) ∈ convexHull ℝ (generators r) :=
    subset_convexHull ℝ (generators r) (Set.mem_image_of_mem point
      (show (a,y) ∈ axis r ×ˢ axis r from ⟨h,hy⟩))
  have l := gen u (by omega)
  have m := gen (u+t) (by omega)
  have n := gen (u+t+t) (by omega)
  change (((u+(t : ℤ) : ℤ) : ℝ), (y : ℝ),
    (((u+(t : ℤ))^2 + y^2 + k : ℤ) : ℝ)) ∈ convexHull ℝ (generators r)
  push_cast at m n ⊢
  apply column (convex_convexHull ℝ (generators r)) _ _ (t : ℝ) _
    (by exact_mod_cast pos) (by exact_mod_cast (show 0 ≤ k by omega))
    (by exact_mod_cast hk.2) _ n m
  simpa only [add_sub_cancel_right] using l

theorem lower (r : ℕ) (hr : 6 ≤ r) : r^4 ≤ 64*(lattice r).ncard := by
  let t := r / 3
  have h := Set.ncard_le_ncard (columns (r := r) (t := t)
    (by unfold t; omega) (by unfold t; omega)) ((box_finite r).subset (bounded r))
  rw [Set.ncard_image_of_injective _ (witness_injective t), Set.ncard_prod,
    Set.ncard_prod, axis_size, axis_size, axis_size] at h
  calc
    r^4 = r^3*r := by ring
    _ ≤ (4*t)^3*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold t; omega) _)
    _ = 64*(t*(r*t^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem table5 (r : ℕ) (hr : 6 ≤ r) :
    (generators r).ncard = r^2 ∧ (lattice r).Finite ∧
    r^4 ≤ 64*(lattice r).ncard ∧ (lattice r).ncard ≤ 2*r^4 :=
  ⟨generator_count r, (box_finite r).subset (bounded r), lower r hr, upper r⟩

end OptimalInner.Table5
