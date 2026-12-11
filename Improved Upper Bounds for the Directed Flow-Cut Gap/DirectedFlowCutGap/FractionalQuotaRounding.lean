import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round a fractional mass quota using at most one extra item price. -/
namespace DirectedFlowCutGap.FractionalQuotaRounding

open scoped BigOperators

variable {ι : Type}

def total (rows : List ι) (f : ι → ℝ) : ℝ := (rows.map f).sum

@[simp] theorem total_empty (f : ι → ℝ) : total [] f = 0 := rfl
@[simp] theorem total_cons (row : ι) (rest : List ι) (f : ι → ℝ) :
    total (row::rest) f = f row + total rest f := rfl
@[simp] theorem total_append (left right : List ι) (f : ι → ℝ) :
    total (left++right) f = total left f + total right f := by simp [total]

theorem total_mono (xs : List ι) (f g : ι → ℝ) (le : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons e tail ih =>
    simp only [total_cons]
    exact add_le_add (le e List.mem_cons_self) (ih fun x inside => le x (List.mem_cons_of_mem _ inside))

theorem total_sub_mul (xs : List ι) (f g : ι → ℝ) (price : ℝ) :
    total xs (fun x => f x - price*g x) = total xs f - price*total xs g := by
  induction xs with
  | nil => simp
  | cons e tail ih => simp only [total_cons,ih]; ring

theorem cutoff (rows : List ι) (weight : ι → ℝ) (quota : ℝ) (positive : 0 < quota)
    (within : quota ≤ total rows weight) :
    ∃ left row right, rows = left++row::right ∧ total left weight < quota ∧ quota ≤ total left weight+weight row := by
  induction rows generalizing quota with
  | nil => simp at within; linarith
  | cons row tail ih =>
    by_cases enough : quota ≤ weight row
    · exact ⟨[],row,tail,rfl,by simpa using positive,by simpa using enough⟩
    · have remaining : 0 < quota-weight row := sub_pos.mpr (lt_of_not_ge enough)
      have fits : quota-weight row ≤ total tail weight := by
        rw [total_cons] at within
        linarith
      obtain ⟨left,pivot,right,split,before,after⟩ := ih (quota-weight row) remaining fits
      refine ⟨row::left,pivot,right,by rw [split]; rfl,?_,?_⟩
      · rw [total_cons]
        linarith
      · rw [total_cons]
        linarith

theorem round_sorted (rows : List ι) (weight cost fraction : ι → ℝ) (quota cap : ℝ)
    (positive : 0 < quota) (masses : ∀ e ∈ rows, 0 < weight e) (prices : ∀ e ∈ rows, 0 ≤ cost e)
    (limits : ∀ e ∈ rows, 0 ≤ fraction e ∧ fraction e ≤ 1)
    (paid : ∀ e ∈ rows, cost e ≤ cap)
    (sorted : rows.Pairwise (fun x y => cost x/weight x ≤ cost y/weight y))
    (quotaMet : quota ≤ total rows (fun e => weight e*fraction e)) :
    ∃ chosen : List ι, List.Sublist chosen rows ∧ quota ≤ total chosen weight ∧
      total chosen cost ≤ total rows (fun e => cost e*fraction e)+cap := by
  have allMass : total rows (fun e => weight e*fraction e) ≤ total rows weight := by
    apply total_mono
    intro row seen
    exact mul_le_of_le_one_right (masses row seen).le (limits row seen).2
  obtain ⟨left,pivot,right,split,before,after⟩ := cutoff rows weight quota positive (quotaMet.trans allMass)
  subst rows
  let p := cost pivot/weight pivot
  have pivotMem : pivot ∈ left++pivot::right := List.mem_append_right _ List.mem_cons_self
  have pNonnegative : 0 ≤ p := div_nonneg (prices pivot pivotMem) (masses pivot pivotMem).le
  have low : ∀ row ∈ left, cost row-p*weight row ≤ 0 := by
    intro row seen
    have order := (List.pairwise_append.mp sorted).2.2 row seen pivot List.mem_cons_self
    exact sub_nonpos.mpr ((div_le_iff₀ (masses row (List.mem_append_left _ seen))).mp order)
  have high : ∀ row ∈ pivot::right, 0 ≤ cost row-p*weight row := by
    intro row seen
    rcases List.mem_cons.mp seen with same | inside
    · subst row
      exact sub_nonneg.mpr ((le_div_iff₀ (masses pivot pivotMem)).mp (le_refl p))
    · have order := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 row inside
      exact sub_nonneg.mpr ((le_div_iff₀ (masses row (List.mem_append_right _ seen))).mp order)
  have leftComparison : total left (fun row => cost row-p*weight row) ≤
      total left (fun row => cost row*fraction row - p*(weight row*fraction row)) := by
    apply total_mono
    intro row inside
    have multiplier := mul_le_mul_of_nonpos_right (limits row (List.mem_append_left _ inside)).2 (low row inside)
    rw [one_mul] at multiplier
    calc
      _ ≤ fraction row*(cost row-p*weight row) := multiplier
      _ = _ := by ring
  have rightComparison : 0 ≤ total (pivot::right) (fun row => cost row*fraction row-p*(weight row*fraction row)) := by
    have expect := total_mono (pivot::right) (fun _ => 0)
      (fun row => cost row*fraction row-p*(weight row*fraction row)) (fun row inside => by
        have nonneg := mul_nonneg (limits row (List.mem_append_right _ inside)).1 (high row inside)
        nlinarith only [nonneg])
    have zeroTotal (xs : List ι) : total xs (fun _ => 0) = 0 := by induction xs <;> simp_all
    simpa only [zeroTotal] using expect
  have wholeComparison : total left (fun row => cost row-p*weight row) ≤
      total (left++pivot::right) (fun row => cost row*fraction row-p*(weight row*fraction row)) := by
    rw [total_append]
    exact leftComparison.trans (le_add_of_nonneg_right rightComparison)
  rw [total_sub_mul,total_sub_mul] at wholeComparison
  have massComparison : p*total left weight ≤ p*total (left++pivot::right) (fun row => weight row*fraction row) :=
    mul_le_mul_of_nonneg_left (before.le.trans quotaMet) pNonnegative
  have cheap : total left cost ≤ total (left++pivot::right) (fun row => cost row*fraction row) := by linarith
  refine ⟨left++[pivot],?_,?_,?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using List.sublist_append_left (left++[pivot]) right
  · simpa only [total_append,total_cons,total_empty,add_zero] using after
  · simpa only [total_append,total_cons,total_empty,add_zero] using add_le_add cheap (paid pivot pivotMem)

theorem round (items : Finset ι) (weight cost fraction : ι → ℝ) (quota cap : ℝ)
    (positive : 0 < quota) (masses : ∀ e ∈ items, 0 < weight e) (prices : ∀ e ∈ items, 0 ≤ cost e)
    (limits : ∀ e ∈ items, 0 ≤ fraction e ∧ fraction e ≤ 1)
    (paid : ∀ e ∈ items, cost e ≤ cap)
    (quotaMet : quota ≤ ∑ e ∈ items, weight e*fraction e) :
    ∃ chosen ⊆ items, quota ≤ ∑ e ∈ chosen, weight e ∧
      ∑ e ∈ chosen, cost e ≤ (∑ e ∈ items, cost e*fraction e)+cap := by
  classical
  let ratio := fun e => cost e/weight e
  let compare := fun x y => decide (ratio x ≤ ratio y)
  let rows := items.toList.mergeSort compare
  have listed (e : ι) : e ∈ rows ↔ e ∈ items := by simp [rows]
  have distinct : rows.Nodup := List.nodup_mergeSort.mpr items.nodup_toList
  have sameSet : rows.toFinset = items := by ext e; simpa using listed e
  have sums (f : ι → ℝ) : total rows f = ∑ e ∈ items, f e := by
    rw [← sameSet,List.sum_toFinset f distinct]
    rfl
  have sorted : rows.Pairwise (fun x y => ratio x ≤ ratio y) := by
    have order := List.pairwise_mergeSort (le := compare)
      (fun a b c first second => decide_eq_true (le_trans (of_decide_eq_true first) (of_decide_eq_true second)))
      (fun x y => by simpa [compare] using le_total (ratio x) (ratio y)) items.toList
    exact order.imp (fun h => of_decide_eq_true h)
  rw [← sums] at quotaMet
  obtain ⟨chosen,subseq,mass,price⟩ := round_sorted rows weight cost fraction quota cap positive
    (fun e seen => masses e ((listed e).mp seen)) (fun e seen => prices e ((listed e).mp seen))
    (fun e seen => limits e ((listed e).mp seen)) (fun e seen => paid e ((listed e).mp seen)) sorted quotaMet
  have nodup : chosen.Nodup := subseq.nodup distinct
  refine ⟨chosen.toFinset,fun e seen => (listed e).mp (subseq.subset (List.mem_toFinset.mp seen)),?_,?_⟩
  · rw [List.sum_toFinset _ nodup]
    exact mass
  · rw [List.sum_toFinset _ nodup,← sums]
    exact price

end DirectedFlowCutGap.FractionalQuotaRounding
