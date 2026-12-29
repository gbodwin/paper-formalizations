import Sweeps
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

open List.MergeSort.Internal
variable {α : Type}
def sort (cmp : α → α → Bool) : ℕ → List α → List α × ℕ :=
  Nat.rec (fun xs => (xs,4*xs.length)) fun _ recSort xs =>
    match xs with
    | [] => ([],0)
    | [a] => ([a],4)
    | a :: b :: l =>
      let halves := splitInTwo ⟨a::b::l,rfl⟩
      let u := recSort halves.1.1
      let v := recSort halves.2.1
      (u.1.merge v.1 cmp, u.2+v.2+16*xs.length)

theorem sort_spec (cmp : α → α → Bool) (k : ℕ) (xs : List α) (h : xs.length ≤ k) :
    (sort cmp k xs).1 = xs.mergeSort cmp ∧ (sort cmp k xs).2 ≤ (16*k+4)*xs.length := by
  induction k generalizing xs with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h),sort]
  | succ k ih =>
    match xs with
    | [] => simp [sort]
    | [a] => simp [sort]
    | a :: b :: l =>
      let H := splitInTwo ⟨a::b::l,rfl⟩
      have hl := H.1.2
      have hr := H.2.2
      have hu := ih H.1.1 (by simp only [List.length_cons] at *;omega)
      have hv := ih H.2.1 (by simp only [List.length_cons] at *;omega)
      constructor
      · rw [List.mergeSort]
        exact congrArg₂ (fun u v : List α => u.merge v cmp) hu.1 hv.1
      · have he : H.1.1.length + H.2.1.length = (a::b::l).length := by omega
        refine le_trans (Nat.add_le_add_right (add_le_add hu.2 hv.2) (16*(a::b::l).length)) ?_
        rw [← mul_add,he]
        exact le_of_eq (by ring)

def order (d : Rows n m) (A : Ids m) :=
  let xs := (List.finRange m).filter (fun e => decide (e ∈ A))
  let v := sort (fun i j => decide (d.cost j ≤ d.cost i)) m xs
  (v.1,8*(m+1)+v.2)

theorem order_spec (d : Rows n m) (A : Ids m) (z : ℕ) (hz : 1 ≤ z) (hm : m+1 ≤ z) :
    (order d A).1 = d.sorted A ∧ (order d A).2 ≤ 64*z^3 := by
  let xs := (List.finRange m).filter (fun e => decide (e ∈ A))
  have hx : xs.length ≤ m := (List.length_filter_le _ _).trans_eq List.length_finRange
  obtain ⟨h,hc⟩ := sort_spec (fun i j => decide (d.cost j ≤ d.cost i)) m xs hx
  refine ⟨h,?_⟩
  have hs : 16*m+4 ≤ 20*z := by omega
  have hm' : xs.length ≤ z := by omega
  have hh := power hm hz 2 (by decide)
  apply le_trans (Nat.add_le_add_left hc (8*(m+1)))
  calc
    _ ≤ 8*z^2+20*z*z := by gcongr
    _ ≤ 64*z^2 := by rw [mul_assoc,← sq];omega
    _ ≤ 64*z^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by decide))

end LightEFTSpanners.NativeWeighted.Layers.Tariff
