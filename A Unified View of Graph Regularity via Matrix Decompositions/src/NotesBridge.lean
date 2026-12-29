import Rectangles
import ApprovedRational

/-! Rectangular Notes §4.2. The square selector is applied once, with a rational
LP optimizer as in the corrected Unified Theorem 19. The reported squared value
is rational. The only real-valued quantities are in the correctness statement. -/

open Finset GraphRegularity GraphRegularity.PositiveSelector
namespace NotesBridge
variable {m n : ℕ}

abbrev Data (m n : ℕ) := Fin m → Fin n → ℚ
abbrev Masks (m n : ℕ) := Finset (Fin m) × Finset (Fin n)
def unit (k : ℕ) : Fin k → ℕ := fun _ => 1

noncomputable def real (A : Data m n) : Notes.Mat (Fin m) (Fin n) :=
  Matrix.of fun i j => (A i j : ℝ)

/-- One nonzero block, from the first m rows to the last n columns. -/
def pad (A : Data m n) : QMat (m+n) := fun p =>
  match finSumFinEquiv.symm p.1, finSumFinEquiv.symm p.2 with
  | .inl i, .inr j => A i j
  | _, _ => 0

theorem pad_nonneg {A : Data m n} (ha : ∀ i j, 0 ≤ A i j) :
    ∀ p, 0 ≤ pad A p := by
  intro p
  unfold pad
  split <;> simp [ha]

def rows (C : Fin (m+n) → Bool) : Finset (Fin m) :=
  univ.filter fun i => C (finSumFinEquiv (.inl i))
def cols (C : Fin (m+n) → Bool) : Finset (Fin n) :=
  univ.filter fun j => C (finSumFinEquiv (.inr j))
def trim (C : Pair (m+n)) : Masks m n := (rows C.1,cols C.2)

def extend (B : Masks m n) : Pair (m+n) :=
  (fun i => Sum.elim (fun a => decide (a ∈ B.1)) (fun _ => false) (finSumFinEquiv.symm i),
   fun j => Sum.elim (fun _ => false) (fun b => decide (b ∈ B.2)) (finSumFinEquiv.symm j))

theorem trim_extend (B : Masks m n) : trim (extend B) = B := by
  apply Prod.ext <;> ext i <;> simp [trim,extend,rows,cols]

theorem split_volume (C : Fin (m+n) → Bool) :
    volN (unit _) C = (rows C).card + (cols C).card := by
  rw [volN,← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp only [rows,cols,card_filter,unit]

theorem volumes (B : Masks m n) :
    volN (unit _) (extend B).1 = B.1.card ∧
    volN (unit _) (extend B).2 = B.2.card := by
  rw [split_volume,split_volume]
  simp [extend,rows,cols]

theorem block_sum (A : Data m n) (C : Pair (m+n)) :
    rect (matrix (pad A)) C = CutReview.weight (real A) (trim C).1 (trim C).2 := by
  rw [rect,Fintype.sum_prod_type,← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  have split_col (i : Fin (m+n)) :
      (∑ j, if inside C (i,j) then matrix (pad A) (i,j) else 0) =
      (∑ j : Fin m, if inside C (i,finSumFinEquiv (.inl j)) then
        matrix (pad A) (i,finSumFinEquiv (.inl j)) else 0) +
      (∑ j : Fin n, if inside C (i,finSumFinEquiv (.inr j)) then
        matrix (pad A) (i,finSumFinEquiv (.inr j)) else 0) := by
    rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp_rw [split_col]
  simp only [inside,matrix,pad,CutReview.weight,trim,rows,cols,real,Matrix.of_apply,
    Equiv.symm_apply_apply,Bool.and_eq_true,ite_and,Finset.sum_ite_irrel,
    Rat.cast_zero,ite_self,sum_const_zero,zero_add,add_zero,sum_filter]

noncomputable def objective (A : Data m n) (C : Pair (m+n)) :=
  |Layers.ratio (matrix (pad A)) (costs (unit _)) C|

theorem objective_eq (A : Data m n) (C : Pair (m+n)) :
    objective A C = |CutReview.weight (real A) (trim C).1 (trim C).2| /
      Real.sqrt ((volN (unit _) C.1:ℝ) * volN (unit _) C.2) := by
  rw [objective,Layers.ratio,block_sum,vol_eq,vol_eq,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem extend_score (A : Data m n) (B : Masks m n) :
    objective A (extend B) = CutReview.score (real A) B.1 B.2 := by
  rw [objective_eq,trim_extend,(volumes B).1,(volumes B).2,CutReview.score]

theorem score_nn (A : Data m n) (B : Masks m n) :
    0 ≤ CutReview.score (real A) B.1 B.2 :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem empty_score (A : Data m n) (B : Masks m n)
    (h : B.1 = ∅ ∨ B.2 = ∅) : CutReview.score (real A) B.1 B.2 = 0 := by
  rcases h with h|h <;> simp [CutReview.score,h]

theorem trim_score (A : Data m n) (C : Pair (m+n)) :
    objective A C ≤ CutReview.score (real A) (trim C).1 (trim C).2 := by
  rw [objective_eq]
  rcases (trim C).1.eq_empty_or_nonempty with h|h
  · simp [h,CutReview.score,CutReview.weight]
  rcases (trim C).2.eq_empty_or_nonempty with g|g
  · simp [g,CutReview.score,CutReview.weight]
  have left : (trim C).1.card ≤ volN (unit _) C.1 := by
    rw [split_volume]
    exact Nat.le_add_right _ _
  have right : (trim C).2.card ≤ volN (unit _) C.2 := by
    rw [split_volume]
    exact Nat.le_add_left _ _
  exact div_le_div_of_nonneg_left (abs_nonneg _)
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (card_pos.mpr h))
      (Nat.cast_pos.mpr (card_pos.mpr g))))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul left right))

/-- Use the full original rectangle on empty dimensions or on an empty
restriction. In the latter case a winning rectangle already has value zero. -/
def fill (B : Masks m n) : Masks m n :=
  if B.1 = ∅ ∨ B.2 = ∅ then (univ,univ) else B

theorem fill_score (A : Data m n) (B : Masks m n) :
    CutReview.score (real A) B.1 B.2 ≤
      CutReview.score (real A) (fill B).1 (fill B).2 := by
  unfold fill
  split
  · rename_i h
    rw [empty_score A B h]
    exact score_nn A _
  · exact le_rfl

theorem fill_nonempty (hm : 0 < m) (hn : 0 < n) (B : Masks m n) :
    (fill B).1.Nonempty ∧ (fill B).2.Nonempty := by
  unfold fill
  split
  · exact ⟨⟨⟨0,hm⟩,mem_univ _⟩,⟨⟨0,hn⟩,mem_univ _⟩⟩
  · rename_i h
    exact ⟨nonempty_iff_ne_empty.mpr (not_or.mp h).1,
      nonempty_iff_ne_empty.mpr (not_or.mp h).2⟩

def chooseMasks (solve : Solver (m+n)) (A : Data m n) : Masks m n :=
  if 0 < m ∧ 0 < n then
    fill (trim ((select solve (pad A) (unit _)).getD (fun _ => true,fun _ => true)))
  else (univ,univ)

theorem valid_masks (solve : Solver (m+n)) (A : Data m n) (hm : 0 < m) (hn : 0 < n) :
    (chooseMasks solve A).1.Nonempty ∧ (chooseMasks solve A).2.Nonempty := by
  rw [chooseMasks,ite_eq_left (And.intro hm hn)]
  exact fill_nonempty hm hn _

/-- There is no oracle requirement if one dimension is zero. -/
def Ready (solve : Solver (m+n)) (A : Data m n) :=
  0 < m → 0 < n → solvesLP solve (pad A) (unit _)

theorem dominates {solve : Solver (m+n)} {A : Data m n}
    (ha : ∀ i j, 0 ≤ A i j) (hs : Ready solve A) (B : Masks m n) :
    CutReview.score (real A) B.1 B.2 ≤
      CutReview.score (real A) (chooseMasks solve A).1 (chooseMasks solve A).2 := by
  by_cases h : B.1 = ∅ ∨ B.2 = ∅
  · rw [empty_score A B h]
    exact score_nn A _
  have l := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp h).1)
  have r := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp h).2)
  have hm : 0 < m := by simpa using l.trans_le (card_le_univ B.1)
  have hn : 0 < n := by simpa using r.trans_le (card_le_univ B.2)
  have hw : 0 < W (unit (m+n)) := by simpa [W,unit] using Nat.add_pos_left hm n
  obtain ⟨C,sel,_,_,best⟩ := absolute (pad_nonneg ha) (hs hm hn) hw
  have hbest : objective A (extend B) ≤ objective A C :=
    best (extend B) (by rw [(volumes B).1]; exact l) (by rw [(volumes B).2]; exact r)
  rw [← extend_score A B,chooseMasks,ite_eq_left (And.intro hm hn),sel,Option.getD_some]
  exact hbest.trans ((trim_score A C).trans (fill_score A (trim C)))

theorem attains {solve : Solver (m+n)} {A : Data m n}
    (ha : ∀ i j, 0 ≤ A i j) (hs : Ready solve A) :
    CutReview.score (real A) (chooseMasks solve A).1 (chooseMasks solve A).2 =
      Notes.topCut 1 (real A) := by
  have best := CutReview.greatest (real A)
  refine le_antisymm (best.2 ⟨chooseMasks solve A,rfl⟩) ?_
  obtain ⟨B,e⟩ := best.1
  exact e ▸ dominates ha hs B

def square (A : Data m n) (B : Masks m n) : ℚ :=
  (∑ i ∈ B.1, ∑ j ∈ B.2, A i j)^2 / ((B.1.card:ℚ) * B.2.card)

theorem score_square (A : Data m n) (B : Masks m n) :
    (square A B : ℝ) = CutReview.score (real A) B.1 B.2 ^ 2 := by
  rw [CutReview.score,div_pow,sq_abs,Real.sq_sqrt (by positivity)]
  simp [square,CutReview.weight,real]

/-- Exact output, including a rational radicand for a possibly irrational norm. -/
def result (solve : Solver (m+n)) (A : Data m n) : Masks m n × ℚ :=
  let B := chooseMasks solve A
  (B,square A B)

theorem correct {solve : Solver (m+n)} {A : Data m n}
    (ha : ∀ i j, 0 ≤ A i j) (hs : Ready solve A) :
    let out := result solve A
    (0 < m → 0 < n → out.1.1.Nonempty ∧ out.1.2.Nonempty) ∧
    CutReview.score (real A) out.1.1 out.1.2 = Notes.topCut 1 (real A) ∧
    0 ≤ out.2 ∧ (out.2:ℝ) = Notes.topCut 1 (real A) ^ 2 ∧
    Real.sqrt (out.2:ℝ) = Notes.topCut 1 (real A) := by
  have h := attains ha hs
  have e : ((result solve A).2:ℝ) = Notes.topCut 1 (real A) ^ 2 :=
    (score_square A (chooseMasks solve A)).trans (congrArg (fun x : ℝ => x^2) h)
  have nn := (score_nn A _).trans_eq h
  exact ⟨valid_masks solve A,h,Rat.cast_nonneg.mp (e.symm ▸ sq_nonneg _ : (0:ℝ) ≤
    (result solve A).2),e,by rw [e,Real.sqrt_sq nn]⟩

theorem empty_input (solve : Solver (m+n)) (A : Data m n) (h : m = 0 ∨ n = 0) :
    result solve A = ((univ,univ),0) ∧ Notes.topCut 1 (real A) = 0 := by
  have no : ¬ (0 < m ∧ 0 < n) := by omega
  have vanishes (B : Masks m n) : CutReview.score (real A) B.1 B.2 = 0 := by
    apply empty_score
    have l : B.1.card ≤ m := by simpa using card_le_univ B.1
    have r : B.2.card ≤ n := by simpa using card_le_univ B.2
    rw [← card_eq_zero,← card_eq_zero]
    omega
  have value : square A (univ,univ) = 0 := by
    have e := score_square A (univ,univ)
    rw [vanishes,zero_pow (by decide : 2 ≠ 0)] at e
    exact_mod_cast e
  refine ⟨?_,?_⟩
  · simp only [result,chooseMasks,ite_eq_right no,value]
  · obtain ⟨B,e⟩ := (CutReview.greatest (real A)).1
    exact e.symm.trans (vanishes B)

theorem zero_input (solve : Solver (m+n)) (A : Data m n) (hz : ∀ i j, A i j = 0) :
    (result solve A).2 = 0 ∧ Notes.topCut 1 (real A) = 0 := by
  constructor
  · simp [result,square,hz]
  · obtain ⟨B,e⟩ := (CutReview.greatest (real A)).1
    exact e.symm.trans (by simp [CutReview.score,CutReview.weight,real,hz])

theorem requests_length :
    (requests (unit (m+n))).length = (m+n)^4 := by
  rw [calls]
  simp [W,unit]
  ring

theorem candidates_bound (solve : Solver (m+n)) (A : Data m n) :
    (pool solve (pad A) (unit _)).length ≤ 2*(m+n)^5 := by
  apply (count solve (pad A) (unit _)).trans
  rw [← calls,requests_length]
  exact le_of_eq (by ring)

end NotesBridge
