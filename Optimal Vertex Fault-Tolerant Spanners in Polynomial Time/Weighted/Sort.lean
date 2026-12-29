import Ledger.Speed

namespace PolynomialVFT.Weighted
open List
variable {α : Type} (cmp : α → α → Bool)

/-- Merge with a comparison and one cons per nonempty two-way step.
At the end we share the remaining suffix. The depth guards are unreachable
on nontrivial lists with the fuel passed by the caller. -/
def combine : ℕ → List α → List α → List α × ℕ
  | 0, xs, _ => (xs,0)
  | _+1, [], ys => (ys,0)
  | _+1, xs, [] => (xs,0)
  | d+1, x::xs, y::ys =>
    if cmp x y then
      let z := combine d xs (y::ys)
      (x::z.1,z.2+2)
    else
      let z := combine d (x::xs) ys
      (y::z.1,z.2+2)

theorem combine_ok (d : ℕ) (xs ys : List α) (hd : xs.length+ys.length ≤ d) :
    (combine cmp d xs ys).1 = merge xs ys cmp ∧
    (combine cmp d xs ys).2 ≤ 2*(xs.length+ys.length) := by
  induction d generalizing xs ys with
  | zero =>
    have hx : xs = [] := length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := length_eq_zero_iff.mp (by omega)
    simp [hx,hy,combine]
  | succ d ih =>
    cases xs with
    | nil => simp [combine]
    | cons x xs =>
      cases ys with
      | nil => simp [combine]
      | cons y ys =>
        simp only [length_cons] at hd
        by_cases h : cmp x y = true
        · obtain ⟨ho,hc⟩ := ih xs (y::ys) (by simp;omega)
          simp only [combine,ite_eq_left h,merge,ho,length_cons] at hc ⊢
          exact ⟨by trivial,by omega⟩
        obtain ⟨ho,hc⟩ := ih (x::xs) ys (by simp;omega)
        simp only [combine,ite_eq_right h,merge,ho,length_cons] at hc ⊢
        exact ⟨by trivial,by omega⟩

/-- Split into contiguous halves. Four units per record budget length
scan, split, and administrative work. Nonempty leaves cost one unit. -/
def sort : ℕ → List α → List α × ℕ
  | 0, xs => (xs,xs.length)
  | _+1, [] => ([],0)
  | _+1, [x] => ([x],1)
  | d+1, x::y::xs =>
    let p := MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
    let l := sort d p.1.val
    let r := sort d p.2.val
    let z := combine cmp (xs.length+2) l.1 r.1
    (z.1,l.2+r.2+z.2+4*(xs.length+2))

theorem sort_ok (d : ℕ) (l : List α) (hd : l.length ≤ 2^d) :
    (sort cmp d l).1 = l.mergeSort cmp ∧
    (sort cmp d l).2 ≤ (6*d+1)*l.length := by
  induction d generalizing l with
  | zero =>
    rw [pow_zero] at hd
    match l with
    | [] => simp [sort]
    | [x] => simp [sort]
    | x::y::xs => simp at hd
  | succ d ih =>
    match l with
    | [] => simp [sort]
    | [x] => simp [sort]
    | x::y::xs =>
      let p := MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
      have hl := p.1.property
      have hr := p.2.property
      simp only [length_cons,pow_succ] at hl hr hd
      have he : p.1.val.length + p.2.val.length = xs.length+2 := by omega
      obtain ⟨el,cl⟩ := ih p.1.val (by omega)
      obtain ⟨er,cr⟩ := ih p.2.val (by omega)
      obtain ⟨ez,cz⟩ := combine_ok cmp (xs.length+2)
        (p.1.val.mergeSort cmp) (p.2.val.mergeSort cmp) (by simp only [length_mergeSort,he,le_refl])
      simp only [length_mergeSort,he] at cz
      rw [sort,mergeSort.eq_3]
      change (combine cmp (xs.length+2) (sort cmp d p.1.val).1 (sort cmp d p.2.val).1).1 =
        merge (p.1.val.mergeSort cmp) (p.2.val.mergeSort cmp) cmp ∧
        (sort cmp d p.1.val).2 + (sort cmp d p.2.val).2 +
          (combine cmp (xs.length+2) (sort cmp d p.1.val).1 (sort cmp d p.2.val).1).2 +
          4*(xs.length+2) ≤ (6*(d+1)+1)*(xs.length+2)
      rw [el,er]
      have hh := Nat.add_le_add cl cr
      rw [← Nat.left_distrib,he] at hh
      exact ⟨ez,by nlinarith only [hh,cz]⟩

end PolynomialVFT.Weighted
