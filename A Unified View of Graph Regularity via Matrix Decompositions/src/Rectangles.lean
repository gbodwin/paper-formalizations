import Notes.Discrepancy
import FiniteMax
noncomputable section
namespace CutReview
open Notes Finset
open scoped Classical

variable {V W : Type*}

theorem single {k : ℕ} {A : Mat V W} (ha : Cut k A) :
    (k = 0 → A = 0) ∧ (k ≤ 1 → ∃ (S : Finset V) (T : Finset W) (r : ℝ), A = r • box S T) := by
  induction ha with
  | zero => exact ⟨fun _ => rfl,fun _ => ⟨∅,∅,0,by simp⟩⟩
  | one ha t =>
    obtain ⟨S,T,rfl⟩ := ha
    exact ⟨by omega,fun _ => ⟨S,T,t,rfl⟩⟩
  | @add i j a b _ _ ih ih' =>
    refine ⟨fun hz => by rw [ih.1 (by omega),ih'.1 (by omega),add_zero], fun h => ?_⟩
    by_cases hi : i = 0
    · rw [ih.1 hi,zero_add]
      exact ih'.2 (by omega)
    rw [ih'.1 (by omega),add_zero]
    exact ih.2 (by omega)
  | mono h _ ih => exact ⟨fun _ => ih.1 (by omega),fun _ => ih.2 (by omega)⟩

variable [Fintype V] [Fintype W]

theorem rank_bound {k : ℕ} {A : Mat V W} (ha : Cut k A) : A.rank ≤ k := by
  induction ha with
  | zero => simp
  | one ha t =>
    obtain ⟨S,T,rfl⟩ := ha
    apply (linear V W).scale _ t
    let f (x : V) : ℝ := if x ∈ S then 1 else 0
    let g (y : W) : ℝ := if y ∈ T then 1 else 0
    have he : box S T = Matrix.vecMulVec f g := by
      ext i j
      by_cases h : i ∈ S <;> simp [Matrix.vecMulVec,f,g,box,h]
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  | add _ _ hx hy => exact (linear V W).add hx hy
  | mono h _ ih => exact ih.trans h

def weight (A : Mat V W) (S : Finset V) (T : Finset W) := ∑ x ∈ S, ∑ y ∈ T, A x y

theorem box_dot (A : Mat V W) (S : Finset V) (T : Finset W) :
    (frob V W).dot (box S T) A = weight A S T := by
  change (∑ x, ∑ y, box S T x y * A x y) = _
  simp [box, ite_mul, ite_and, weight]

theorem box_norm (S : Finset V) (T : Finset W) :
    F (box S T) = Real.sqrt ((S.card:ℝ) * T.card) := by
  rw [F,Geometry.size,box_dot]
  congr 1
  calc
    _ = ∑ _x ∈ S, ∑ _y ∈ T, (1:ℝ) := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      simp [box,hx,hy]
    _ = _ := by simp

theorem classical_bound (A : Mat V W) (S : Finset V) (T : Finset W) :
    |weight A S T| ≤ Real.sqrt ((Fintype.card V:ℝ) * Fintype.card W) * topCut 1 A := by
  have hm : Cut 1 (box S T) := by simpa using cut_one S T 1
  rw [← box_dot,mul_comm]
  apply ((frob V W).test (atomic (boxes V W)) hm A).trans
  refine mul_le_mul_of_nonneg_left ?_ (Geometry.restricted_nn ..)
  rw [show (frob V W).size (box S T) = _ from box_norm S T]
  exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr (card_le_univ S))
    (Nat.cast_le.mpr (card_le_univ T)) (by positivity) (by positivity))

def score (A : Mat V W) (S : Finset V) (T : Finset W) :=
  |weight A S T| / Real.sqrt ((S.card:ℝ)*T.card)

theorem greatest (A : Mat V W) :
    IsGreatest (Set.range fun p : Finset V × Finset W => score A p.1 p.2) (topCut 1 A) := by
  have hn : 0 ≤ topCut 1 A := Geometry.restricted_nn ..
  have ht (S : Finset V) (T : Finset W) : score A S T ≤ topCut 1 A := by
    rw [score,← box_norm,← box_dot]
    rcases (Geometry.size_nn (frob V W) (box S T)).eq_or_lt with h|h
    · rw [F,← h,div_zero]; exact hn
    exact (div_le_iff₀ h).mpr ((frob V W).test (atomic (boxes V W))
      (k:=1) (by change Cut 1 _; simpa using cut_one S T 1) A)
  refine ⟨?_,by rintro _ ⟨p,rfl⟩; exact ht p.1 p.2⟩
  obtain ⟨Q,hq,hp,he⟩ := (FiniteMax.cut_max 1 A).1
  obtain ⟨S,T,r,rfl⟩ := (single hq).2 le_rfl
  refine ⟨(S,T),le_antisymm (ht S T) ?_⟩
  by_cases hz : F (box S T) = 0
  · have hb : box S T = 0 := by
      apply (frob V W).definite
      rw [← Geometry.size_sq,show (frob V W).size _ = 0 from hz]; simp
    rw [← he,hb,smul_zero,Geometry.size,Geometry.zero_left,Real.sqrt_zero]
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hb := lt_of_le_of_ne (Geometry.size_nn (frob V W) (box S T)) (Ne.symm hz)
  change topCut 1 A ≤ score A S T
  rw [score,← box_norm,← box_dot,le_div_iff₀ hb]
  rw [← he]
  rw [Geometry.comm,Geometry.scale,Geometry.scale,Geometry.comm _ (box S T) (r • box S T),Geometry.scale] at hp
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,Geometry.size_sq,Geometry.size_sq,Geometry.scale,Geometry.comm _ (box S T) (r • box S T),
    Geometry.scale,sq_abs]
  by_cases hr : r = 0
  · rw [hr,zero_mul,zero_mul]; exact sq_nonneg _
  rw [mul_left_cancel₀ hr hp]
  exact le_of_eq (by ring)
end CutReview
