import GraphRegularity.Projection

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {V : Type} [Fintype V]

abbrev Mat (V : Type) := V × V → ℝ
abbrev Cut (V : Type) := (V → Bool) × (V → Bool)
def inside (C : Cut V) (p : V × V) : Bool := C.1 p.1 && C.2 p.2
def rect (A : Mat V) (C : Cut V) := ∑ p, if inside C p then A p else 0
def full (d : V → ℝ) (H : Mat V) : Mat V := fun p => d p.1 * d p.2 * H p
def mass (d : V → ℝ) := ∑ v, d v
def root (d : V → ℝ) (p : V × V) := Real.sqrt (d p.1 * d p.2)
def input (A : Mat V) (d : V → ℝ) : Vec (V × V) :=
  WithLp.toLp 2 fun p => A p / root d p
def atom (d : V → ℝ) (C : Cut V) : Vec (V × V) :=
  WithLp.toLp 2 fun p => if inside C p then root d p else 0
def output (A : Mat V) (d : V → ℝ) (i : ℕ) : Mat V :=
  fun p => approx (input A d) (atom d) i p / root d p

def Pseudo (A : Mat V) (d : V → ℝ) (r : ℕ) (B : ℝ) : Prop :=
  (∀ v, 0 < d v) ∧ mass d * ‖approx (input A d) (atom d) r‖ ≤ B

variable (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v)
include hd

theorem mass_nn : 0 ≤ mass d := sum_nonneg fun i _ => (hd i).le

omit [Fintype V] in
theorem root_pos (p : V × V) : 0 < root d p :=
  Real.sqrt_pos.mpr (mul_pos (hd _) (hd _))

omit [Fintype V] in
theorem root_sq (p : V × V) : root d p ^ 2 = d p.1 * d p.2 :=
  Real.sq_sqrt (mul_pos (hd _) (hd _)).le

theorem root_sum : ∑ p, root d p ^ 2 = mass d ^ 2 := by
  simp_rw [root_sq hd]
  rw [Fintype.sum_prod_type, mass, sq, sum_mul]
  simp_rw [mul_sum]

theorem atom_bound (C : Cut V) : ‖atom d C‖ ≤ mass d := by
  apply le_of_sq_le_sq _ (mass_nn hd)
  rw [EuclideanSpace.real_norm_sq_eq, ← root_sum hd]
  apply sum_le_sum
  intro p _
  change (if inside C p then root d p else 0) ^ 2 ≤ _
  split <;> simp [sq_nonneg]

theorem residual_entry (i : ℕ) (p : V × V) :
    (A - full d (output A d i)) p =
    (input A d - approx (input A d) (atom d) i) p * root d p := by
  change A p - d p.1 * d p.2 * (_ / root d p) =
    (A p / root d p - (approx (input A d) (atom d) i).ofLp p) * root d p
  rw [← root_sq hd p]
  have hp := root_pos hd p
  field_simp

theorem lemma7 (i : ℕ) (C : Cut V) :
    |rect (A - full d (output A d i)) C| ≤ mass d * phi (input A d) (atom d) i := by
  let z := input A d - approx (input A d) (atom d) i
  have hrect : rect (A - full d (output A d i)) C = ⟪z, atom d C⟫ := by
    rw [rect, PiLp.inner_apply]
    apply sum_congr rfl
    intro p _
    rw [residual_entry A hd, Real.inner_apply]
    change (if inside C p then z p * root d p else 0) =
      z p * (if inside C p then root d p else 0)
    split <;> simp
  rw [hrect, mul_comm]
  exact (residual (input A d) (atom d) i C).trans
    (mul_le_mul_of_nonneg_left (atom_bound hd C) (norm_nonneg _))

theorem cuts (i : ℕ) : ∃ (C : Fin i → Cut V) (c : Fin i → ℝ),
    ∀ p, output A d i p = ∑ k, if inside (C k) p then c k else 0 := by
  obtain ⟨c,hc⟩ := expansion (input A d) (atom d) i
  refine ⟨fun k => pick (input A d) (atom d) k.val,c,fun p => ?_⟩
  rw [output, ← hc, div_eq_iff (root_pos hd p).ne', sum_mul]
  let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V × V => ℝ) p
  change ev _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simp [ev, atom, ite_mul]

omit hd in
theorem lemma10 {r : ℕ} {B : ℝ} (hr : 0 < r) (h : Pseudo A d r B) :
    ∃ i < r, ∀ C, |rect (A - full d (output A d i)) C| * Real.sqrt r ≤ B := by
  obtain ⟨i,hi,hs⟩ := small_step (input A d) (atom d) r hr
  refine ⟨i,hi,fun C => ?_⟩
  apply (mul_le_mul_of_nonneg_right (lemma7 A h.1 i C) (Real.sqrt_nonneg _)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (mass_nn h.1)).trans h.2

abbrev Label (i : ℕ) := Fin i → Bool × Bool

omit hd in
omit [Fintype V] in
theorem refinement {i : ℕ} {H : Mat V} (C : Fin i → Cut V) (c : Fin i → ℝ)
    (h : ∀ p, H p = ∑ k, if inside (C k) p then c k else 0) :
    ∃ f : V → Label i, ∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → H p = H q := by
  refine ⟨fun v k => ((C k).1 v,(C k).2 v), fun p q hp hq => ?_⟩
  rw [h,h]
  apply sum_congr rfl
  intro k _
  have u : (C k).1 p.1 = (C k).1 q.1 := congrArg Prod.fst (congrFun hp k)
  have v : (C k).2 p.2 = (C k).2 q.2 := congrArg Prod.snd (congrFun hq k)
  rw [inside,inside,u,v]

omit hd in
theorem label_card (i : ℕ) : Fintype.card (Label i) = 4^i := by
  simp [Label, Fintype.card_prod]

omit hd in
theorem theorem11 {r : ℕ} {B : ℝ} (hr : 0 < r) (h : Pseudo A d r B) :
    ∃ i < r, ∃ f : V → Label i,
    (∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → output A d i p = output A d i q) ∧
    ∀ C, |rect (A - full d (output A d i)) C| * Real.sqrt r ≤ B := by
  obtain ⟨i,hi,he⟩ := lemma10 A hr h
  obtain ⟨C,c,hc⟩ := cuts A h.1 i
  obtain ⟨f,hf⟩ := refinement C c hc
  exact ⟨i,hi,f,hf,he⟩

end GraphRegularity
