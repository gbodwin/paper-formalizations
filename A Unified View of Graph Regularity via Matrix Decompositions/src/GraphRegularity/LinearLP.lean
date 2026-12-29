import GraphRegularity.Tangent
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Layers
open GraphRegularity.Appendix
variable {V : Type} [Fintype V]

-- CR and CC specify the pinned rows and columns, U provides just their chosen bits.
structure Form (A : Mat V) (d : V → ℝ) (a b : ℝ)
    (CR CC : V → Prop) (U : Cut V) where
  t : ℝ
  x : V → ℝ
  y : V → ℝ
  z : Mat V
  hx : ∀ i, 0 ≤ x i ∧ x i ≤ t
  hy : ∀ i, 0 ≤ y i ∧ y i ≤ t
  norm : b * (∑ i, d i * x i) + a * (∑ i, d i * y i) = 1
  upper : ∀ p, z p ≤ x p.1 ∧ z p ≤ y p.2
  lower : ∀ p, 0 ≤ z p ∧ x p.1 + y p.2 - t ≤ z p
  rows : ∀ i, CR i → x i = if U.1 i then t else 0
  cols : ∀ i, CC i → y i = if U.2 i then t else 0

variable {A : Mat V} {d : V → ℝ} {a b : ℝ} {CR CC : V → Prop} {U : Cut V}

def Form.unpack (L : Form A d a b CR CC U)
    (cover : ∀ p, A p < 0 → CR p.1 ∨ CC p.2)
    (row : ∃ i, CR i ∧ 0 < d i ∧ U.1 i)
    (col : ∃ i, CC i ∧ 0 < d i ∧ U.2 i) : LP A d a b where
  t := L.t
  x := L.x
  y := L.y
  z := L.z
  hx := L.hx
  hy := L.hy
  norm := L.norm
  upper := L.upper
  tight := by
    intro p h
    apply le_antisymm (le_min (L.upper p).1 (L.upper p).2)
    have hl := L.lower p
    rcases cover p h with h|h
    · have he := L.rows _ h
      split at he
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    · have he := L.cols _ h
      split at he
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  row := by
    obtain ⟨i,hi,hp,he⟩ := row
    exact ⟨i,hp,by rw [L.rows i hi,ite_eq_left he]⟩
  col := by
    obtain ⟨i,hi,hp,he⟩ := col
    exact ⟨i,hp,by rw [L.cols i hi,ite_eq_left he]⟩

theorem linear_witness (A : Mat V) (d : V → ℝ) (U : Cut V)
    (ha : 0 < a) (hb : 0 < b) (hua : vol d U.1 = a) (hub : vol d U.2 = b)
    (CR CC : V → Prop) :
    ∃ L : Form A d a b CR CC U, 2*a*b * objective A L.z = rect A U := by
  let t := (2*a*b)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let x (i) := if U.1 i then t else 0
  let y (i) := if U.2 i then t else 0
  let z (p : V × V) := if inside U p then t else 0
  refine ⟨⟨t,x,y,z,?_,?_,?_,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩,?_⟩
  · intro i; unfold x; split <;> simp [ht.le]
  · intro i; unfold y; split <;> simp [ht.le]
  · have hx : (∑ i, d i*x i) = a*t := by
      rw [← hua,vol,sum_mul]
      apply sum_congr rfl
      intro i _
      unfold x
      split <;> simp
    have hy : (∑ i, d i*y i) = b*t := by
      rw [← hub,vol,sum_mul]
      apply sum_congr rfl
      intro i _
      unfold y
      split <;> simp
    rw [hx,hy]
    unfold t
    field_simp
    ring
  · intro p
    cases h : U.1 p.1 <;> cases g : U.2 p.2 <;> simp [x,y,z,inside,h,g,ht.le]
  · intro p
    cases h : U.1 p.1 <;> cases g : U.2 p.2 <;> simp [x,y,z,inside,h,g,ht.le]
  · change 2*a*b * objective A z = rect A U
    rw [objective,mul_sum,rect]
    apply sum_congr rfl
    intro p _
    unfold z t
    split
    · field_simp
    · ring

theorem amgm {u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    2 * Real.sqrt (a*b) * Real.sqrt (u*v) ≤ b*u+a*v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (b*u-a*v)]

theorem exact_lp (L : Form A d a b CR CC U)
    (cover : ∀ p, A p < 0 → CR p.1 ∨ CC p.2)
    (row : ∃ i, CR i ∧ 0 < d i ∧ U.1 i)
    (col : ∃ i, CC i ∧ 0 < d i ∧ U.2 i)
    (hd : ∀ i, 0 ≤ d i) (ha : 0 < a) (hb : 0 < b)
    (hua : vol d U.1 = a) (hub : vol d U.2 = b) (hu : 0 ≤ rect A U)
    (optimal : ∀ L' : Form A d a b CR CC U, objective A L'.z ≤ objective A L.z) :
    ∃ t ∈ levels L.x L.y, let C := (threshold L.x t, threshold L.y t)
      0 < vol d C.1 ∧ 0 < vol d C.2 ∧ ratio A d U ≤ ratio A d C := by
  obtain ⟨L',he⟩ := linear_witness A d U ha hb hua hub CR CC
  have hl : rect A U ≤ 2*a*b * objective A L.z :=
    he.ge.trans (mul_le_mul_of_nonneg_left (optimal L') (by positivity))
  have ho : 0 ≤ objective A L.z :=
    nonneg_of_mul_nonneg_right (hu.trans hl) (by positivity : 0 < 2*a*b)
  obtain ⟨t,ht,hh⟩ := rounding (L.unpack cover row col) hd
  let C : Cut V := (threshold L.x t,threshold L.y t)
  change 0 < vol d C.1 ∧ 0 < vol d C.2 ∧ objective A L.z * den d a b C ≤ rect A C at hh
  refine ⟨t,ht,hh.1,hh.2.1,?_⟩
  change ratio A d U ≤ ratio A d C
  rw [ratio,ratio,hua,hub]
  apply le_trans (b := 2 * Real.sqrt (a*b) * objective A L.z)
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [show 2 * Real.sqrt (a*b) * objective A L.z * Real.sqrt (a*b) =
      2 * (Real.sqrt (a*b))^2 * objective A L.z by ring,Real.sq_sqrt (by positivity)]
    linarith only [hl]
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hh.1 hh.2.1))).mpr
    apply le_trans _ hh.2.2
    rw [mul_right_comm,mul_comm (objective A L.z)]
    exact mul_le_mul_of_nonneg_right (amgm ha hb hh.1 hh.2.1) ho

end GraphRegularity.Layers
