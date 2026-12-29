import Notes.Core
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

noncomputable section
namespace Notes
open Finset

section Atoms
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A derivation is a binary sum with at most k scalar multiples of atoms as leaves. -/
inductive Cost (C : Set E) : ℕ → E → Prop
  | zero (k) : Cost C k 0
  | one {a} (ha : a ∈ C) (r : ℝ) : Cost C 1 (r • a)
  | add {i j a b} : Cost C i a → Cost C j b → Cost C (i+j) (a+b)
  | mono {i j a} : i ≤ j → Cost C i a → Cost C j a

def atomic (C : Set E) : Budget E where
  fits := Cost C
  zero := Cost.zero
  add := Cost.add
  mono := Cost.mono
  scale := by
    intro i a h r
    induction h with
    | zero k => rw [smul_zero]; exact .zero _
    | one ha t => rw [smul_smul]; exact .one ha _
    | add _ _ hl hr => rw [smul_add]; exact .add hl hr
    | mono h _ ih => exact .mono h ih

theorem cost_sum {α : Type*} (C : Set E) (s : Finset α) (f : α → E)
    (hf : ∀ a ∈ s, Cost C 1 (f a)) : Cost C s.card (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, sum_insert ha, add_comm (f a)]
    exact .add (ih fun x hx => hf x (mem_insert_of_mem hx)) (hf _ (mem_insert_self ..))
end Atoms

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def hilbertGeom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Geometry H where
  dot := inner ℝ
  comm a b := real_inner_comm b a
  add _ _ _ := inner_add_left _ _ _
  scale r a b := real_inner_smul_left a b r
  nn a := by rw [real_inner_self_eq_norm_sq]; positivity
  definite a h := by simpa using h

theorem theorem12 (C : Set H) (A : H) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ k ≤ steps f (rounds e), ∃ B, Cost C k B ∧
      (hilbertGeom H).restricted (atomic C) (f k) (A-B) ≤ e * ‖A‖ := by
  have ht : (hilbertGeom H).size A = ‖A‖ := by
    change √(inner ℝ A A) = _
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← ht]
  exact (hilbertGeom H).strong (atomic C) A he f
end Abstract

variable {V W : Type*}
abbrev Mat (V W : Type*) := Matrix V W ℝ

open scoped Classical in
def box (S : Finset V) (T : Finset W) : Mat V W :=
  Matrix.of fun x y => if x ∈ S ∧ y ∈ T then 1 else 0

def boxes (V W : Type*) : Set (Mat V W) := {M | ∃ S T, M = box S T}

abbrev Cut (k : ℕ) (A : Mat V W) := Cost (boxes V W) k A

theorem cut_one (S : Finset V) (T : Finset W) (r : ℝ) : Cut 1 (r • box S T) :=
  Cost.one (C := boxes V W) (a := box S T) ⟨S,T,rfl⟩ r

variable [Fintype V] [Fintype W]

def frob (V W : Type*) [Fintype V] [Fintype W] : Geometry (Mat V W) where
  dot A B := ∑ i, ∑ j, A i j * B i j
  comm _ _ := by simp_rw [mul_comm]
  add _ _ _ := by simp [add_mul, sum_add_distrib]
  scale _ _ _ := by simp [mul_sum, mul_assoc]
  nn _ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  definite A h := by
    ext i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg
      (s := univ) fun y _ => mul_self_nonneg (A x y))).mp h i (mem_univ _)
    have hj := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_self_nonneg (A i y))).mp hi j (mem_univ _)
    simpa using hj

def linear (V W : Type*) [Fintype V] [Fintype W] : Budget (Mat V W) where
  fits k A := A.rank ≤ k
  zero _ := by simp
  add := by
    intro i j A B ha hb
    refine le_trans ?_ (Nat.add_le_add ha hb)
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  scale := by
    intro i A ha r
    refine le_trans ?_ ha
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ r (LinearMap.mem_range_self _ v)
  mono := fun h ha => ha.trans h

abbrev F (A : Mat V W) := (frob V W).size A
abbrev topRank (k : ℕ) (A : Mat V W) := (frob V W).restricted (linear V W) k A
abbrev topCut (k : ℕ) (A : Mat V W) := (frob V W).restricted (atomic (boxes V W)) k A

theorem theorem2 (A : Mat V W) {e : ℝ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    ∃ B : Mat V W, (B.rank : ℝ) < k / e^2 ∧ topRank k (A-B) ≤ e * F A := by
  obtain ⟨j,hj,B,hB,h⟩ := (frob V W).weak (linear V W) A he hk
  exact ⟨B,lt_of_le_of_lt (Nat.cast_le.mpr (show B.rank ≤ j from hB)) hj,h⟩

theorem theorem1 (A : Mat V W) {e : ℝ} (he : 0 < e) :
    ∃ B : Mat V W, (B.rank : ℝ) < 1 / e^2 ∧ topRank 1 (A-B) ≤ e * F A := by
  simpa using theorem2 A he (Nat.zero_lt_one)

theorem theorem3 (A : Mat V W) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ k ≤ steps f (rounds e), ∃ B : Mat V W, B.rank ≤ k ∧ topRank (f k) (A-B) ≤ e * F A :=
  (frob V W).strong (linear V W) A he f

theorem theorem5 (A : Mat V W) {e : ℝ} (he : 0 < e) {k : ℕ} (hk : 0 < k) :
    ∃ j : ℕ, (j : ℝ) < k / e^2 ∧ ∃ B, Cut j B ∧ topCut k (A-B) ≤ e * F A :=
  (frob V W).weak (atomic (boxes V W)) A he hk

theorem theorem4 (A : Mat V W) {e : ℝ} (he : 0 < e) :
    ∃ j : ℕ, (j : ℝ) < 1 / e^2 ∧ ∃ B, Cut j B ∧ topCut 1 (A-B) ≤ e * F A := by
  simpa using theorem5 A he Nat.zero_lt_one

theorem theorem6 (A : Mat V W) {e : ℝ} (he : 0 < e) (f : ℕ → ℕ) :
    ∃ k ≤ steps f (rounds e), ∃ B, Cut k B ∧ topCut (f k) (A-B) ≤ e * F A :=
  (frob V W).strong (atomic (boxes V W)) A he f

end Notes
