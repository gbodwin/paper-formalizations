import Spanning.LevelPositions

namespace Spanning.Levels
open Shuffle Finset
variable {V : Type} {n : ℕ} {xs : List V} {f : ℕ → Option V} {a : ℕ → ℕ} {b : ℕ}

theorem fetch (h : Mirrors f a b xs) {t : List ℕ}
    (ok : t ∈ rolls xs.length xs.length) (k : ℕ) :
    (Shuffle.read some a b (fun _ => false) (t.take k)).out.filterMap f =
      (Shuffle.read f a b (fun _ => false) (t.take k)).out := by
  induction k generalizing a b xs t with
  | zero => simp [Shuffle.read]
  | succ k ih =>
    cases t with
    | nil => rfl
    | cons i is =>
      have lim : i < xs.length ∧ is ∈ rolls (xs.length-1) (xs.length-1) := by
        cases xs with
        | nil => simp [rolls] at ok
        | cons x xs => exact roll_cons.mp ok
      have e := ih (h.shift lim.1) (t := is) (by rw [advance_length]; exact lim.2)
      simp [List.take_succ_cons,Shuffle.read,h i lim.1,e]

theorem fetch_all (xs : List V) :
    (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simpa [Function.comp_def] using congrArg (List.cons x) ih

theorem fetch_pos [DecidableEq V] (nd : xs.Nodup) (ys : List ℕ) :
    (positions 0 xs.length ys).filterMap (fun i => xs[i]?) =
      xs.filter fun w => decide (w ∈ (ys.filterMap (fun i => xs[i]?)).toFinset) := by
  let F := fun w => decide (w ∈ (ys.filterMap (fun i => xs[i]?)).toFinset)
  have e := List.filter_filterMap (p := F) (l := List.range xs.length) (f := fun i => xs[i]?)
  rw [fetch_all] at e
  rw [positions,← List.range_eq_range',List.filterMap_filter,e]
  apply List.filterMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  have same : F xs[i] = true ↔ i ∈ ys := by
    simp only [F,decide_eq_true_eq,List.mem_toFinset,List.mem_filterMap]
    constructor
    · rintro ⟨j,hj,eq⟩
      have u := (List.Nodup.getElem?_inj h nd).mp ((List.getElem?_eq_getElem h).trans eq.symm)
      exact u.symm ▸ hj
    · exact fun m => ⟨i,m,List.getElem?_eq_getElem h⟩
  rw [List.getElem?_eq_getElem h]
  simp [Option.filter,same]

end Spanning.Levels
