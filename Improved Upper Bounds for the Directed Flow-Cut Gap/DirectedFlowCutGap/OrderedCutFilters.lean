import Mathlib.Data.List.Sublists
import Mathlib.Data.Rat.Lemmas

/-! Preserve the first minimizing cut when removing unused candidates. -/
namespace DirectedFlowCutGap.OrderedCutFilters

theorem sublists_filter_order {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).sublists = xs.sublists.filter (fun ys => ys.all p) := by
  have reverseOrder (ys : List α) : (ys.filter p).sublists' = ys.sublists'.filter (fun zs => zs.all p) := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      by_cases allowed : p a = true
      · simp only [List.filter_cons,allowed,ite_true,List.sublists'_cons,ih,List.filter_append,List.filter_map]
        simp [Function.comp_def,allowed]
      · have skip : p a = false := by cases h : p a <;> simp_all
        simp only [List.filter_cons,skip,Bool.false_eq_true,ite_false,List.sublists'_cons,ih,List.filter_append,List.filter_map]
        simp [Function.comp_def,skip]
  rw [List.sublists_eq_sublists',List.sublists_eq_sublists',List.filter_map,← List.filter_reverse,reverseOrder]
  simp only [Function.comp_def,List.all_reverse]

private theorem minimum_le {α β : Type*} [LinearOrder β] {score : α → β} {xs : List α} {a b : α}
    (selected : xs.minOn? score = some a) (present : b ∈ xs) : score a ≤ score b := by
  simpa only [selected,Option.get_some] using List.apply_get_minOn?_le_of_mem (f := score) present

theorem filtered_minimum {α β : Type*} [LinearOrder β] (score : α → β) (keep : α → Bool) (xs : List α)
    {selected : α} (chosen : xs.minOn? score = some selected) (kept : keep selected = true) :
    (xs.filter keep).minOn? score = some selected := by
  induction xs generalizing selected with
  | nil => simp at chosen
  | cons a rest ih =>
    rw [List.minOn?_cons] at chosen
    cases old : rest.minOn? score with
    | none =>
      have empty : rest = [] := by
        by_contra nonempty
        have found : (rest.minOn? score).isSome = true := List.isSome_minOn?_iff.mpr nonempty
        simp only [old,Option.isSome_none,Bool.false_eq_true] at found
      subst rest
      have same : a = selected := Option.some.inj chosen
      subst selected
      simp [kept]
    | some b =>
      by_cases comesFirst : score a ≤ score b
      · have same : a = selected := by simpa only [old,Option.elim_some,minOn_eq_left comesFirst,Option.some.injEq] using chosen
        subst selected
        simp only [List.filter_cons,kept,ite_true,List.minOn?_cons]
        cases next : (rest.filter keep).minOn? score with
        | none => rfl
        | some c =>
          have included : c ∈ rest := (List.mem_filter.mp (List.minOn?_mem next)).1
          exact congrArg some (minOn_eq_left (comesFirst.trans (minimum_le old included)))
      · have same : b = selected := by simpa only [old,Option.elim_some,minOn_eq_right comesFirst,Option.some.injEq] using chosen
        subst selected
        have preserves := ih old kept
        cases leading : keep a with
        | false => simp only [List.filter_cons,leading,Bool.false_eq_true,ite_false,preserves]
        | true => simp only [List.filter_cons,leading,ite_true,List.minOn?_cons,preserves,Option.elim_some,minOn_eq_right comesFirst]

theorem minimum_congr {α β : Type*} [LinearOrder β] (score next : α → β) (xs : List α)
    (same : ∀ x ∈ xs, score x=next x) : xs.minOn? score = xs.minOn? next := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih (fun x h => same x (List.mem_cons_of_mem _ h))
    rw [List.minOn?_cons,List.minOn?_cons,← tail]
    cases found : rest.minOn? score with
    | none => rfl
    | some b =>
      have bMem := List.minOn?_mem found
      have sb := same b (List.mem_cons_of_mem _ bMem)
      have sa := same a List.mem_cons_self
      simp only [Option.elim_some,minOn,sa,sb]

end DirectedFlowCutGap.OrderedCutFilters
