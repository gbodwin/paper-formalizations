import Spanning.Perms

/-! Fisher–Yates, interchanging index i with the front, then advancing
the left boundary. The suffix describes the remaining array cells. -/
namespace Spanning.Shuffle
open Finset
variable {V : Type}

def rolls (d : ℕ) : ℕ → Finset (List ℕ)
| 0 => {[]}
| k+1 => ((range d) ×ˢ rolls (d-1) k).image fun t => t.1 :: t.2

theorem roll_cons {d k i : ℕ} {is : List ℕ} :
    i::is ∈ rolls d (k+1) ↔ i < d ∧ is ∈ rolls (d-1) k := by
  simp [rolls]

def advance : List V → ℕ → List V
| [],_ => []
| _::xs,0 => xs
| x::xs,i+1 => xs.set i x

theorem advance_length (xs : List V) (i : ℕ) :
    (advance xs i).length = xs.length-1 := by
  cases xs <;> cases i <;> simp [advance]

theorem set_perm (xs : List V) (x : V) (i : ℕ) (a : i < xs.length) :
    (xs[i] :: xs.set i x).Perm (x::xs) := by
  induction xs generalizing i with
  | nil => simp at a
  | cons y ys ih =>
    cases i with
    | zero => exact List.Perm.swap .. 
    | succ i =>
      have b : i < ys.length := by simpa using a
      simp only [List.getElem_cons_succ,List.set_cons_succ]
      exact (List.Perm.swap ..).trans (((ih i b).cons y).trans (List.Perm.swap ..))

theorem advance_perm (xs : List V) (i : ℕ) (a : i < xs.length) :
    (xs[i] :: advance xs i).Perm xs := by
  cases xs with
  | nil => simp at a
  | cons x xs =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ i => exact set_perm xs x i (by simpa using a)

def emit (xs : List V) : List ℕ → List V
| [] => []
| i::is => if a : i < xs.length then xs[i] :: emit (advance xs i) is else []

theorem emit_perm {xs : List V} {t : List ℕ} (ok : t ∈ rolls xs.length xs.length) :
    (emit xs t).Perm xs := by
  induction t generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs => simp [rolls] at ok
  | cons i is ih =>
    cases xs with
    | nil => simp [rolls] at ok
    | cons x xs =>
      rw [List.length_cons,roll_cons] at ok
      have a : i < (x::xs).length := ok.1
      have h := ih (xs := advance (x::xs) i) (by rw [advance_length]; exact ok.2)
      rw [emit,dite_eq_left a]
      exact (h.cons _).trans (advance_perm _ _ a)

theorem emit_inj {xs : List V} (nd : xs.Nodup) :
    Set.InjOn (emit xs) (rolls xs.length xs.length) := by
  intro t ht u hu h
  change t ∈ rolls xs.length xs.length at ht
  change u ∈ rolls xs.length xs.length at hu
  induction t generalizing xs u with
  | nil =>
    cases xs with
    | nil => exact (mem_singleton.mp hu).symm
    | cons x xs => simp [rolls] at ht
  | cons i is ih =>
    cases xs with
    | nil => simp [rolls] at ht
    | cons x xs =>
      cases u with
      | nil => simp [rolls] at hu
      | cons j js =>
        rw [List.length_cons,roll_cons] at ht hu
        have a : i < (x::xs).length := ht.1
        have b : j < (x::xs).length := hu.1
        rw [emit,dite_eq_left a,emit,dite_eq_left b,List.cons.injEq] at h
        have e := nd.eq_of_getElem_eq a b h.1
        subst j
        have p := (List.nodup_cons.mp ((advance_perm _ _ a).nodup_iff.mpr nd)).2
        exact congrArg (List.cons i) (ih p h.2 (by rw [advance_length]; exact ht.2)
          (by rw [advance_length]; exact hu.2))

end Spanning.Shuffle
