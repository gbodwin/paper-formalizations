import UniqueShortestPaths.Shifts
import UniqueShortestPaths.Extract

/-! Page 31. The number of faces tests whether the colorful cuts can
be matched by a choice of gray cuts. It does not test a fixed choice. -/
namespace UniqueShortestPaths.Shift
open Surface
variable {I J V : Type*} {P : I → Path V} {Q : J → Path V}

def owner (Q : J → Path V) : Dart Q → J
  | .inl i => i
  | .inr s => s.1

def marked {Q : J → Path V} (d : Dart Q) := ∃ j, d = Sum.inl j

variable [LinearOrder V]

theorem descends (h : ∀ i, up (P i)) (d : Dart P) :
    marked d ↔ ¬ (ends P d).1 < (ends P d).2 := by
  cases d with
  | inl i => exact iff_of_true ⟨i,rfl⟩ (backward (h i))
  | inr s =>
    have hu : (ends P (.inr s)).1 < (ends P (.inr s)).2 :=
      forward (h s.1) _ (List.get_mem _ _)
    exact iff_of_false (by simp [marked]) (not_not.mpr hu)

theorem some_descent (Q : J → Path V) (j : J) :
    ∃ d, owner Q d = j ∧ ¬ (ends Q d).1 < (ends Q d).2 := by
  by_cases h : up (Q j)
  · exact ⟨.inl j,rfl,backward h⟩
  have e := mt (@ascent _ (Q j) _) h
  push Not at e
  obtain ⟨a,ha,hn⟩ := e
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  exact ⟨.inr ⟨j,i⟩,rfl,not_lt_of_ge hn⟩

variable (m : Dart P ≃ Dart Q) (hm : ∀ d, ends P d = ends Q (m d))
include hm

/-- This permutation of face indices witnesses one incident colorful
cut per gray face. The actual edge is m (.inl i), even for parallel sides. -/
theorem recut [Fintype I] [Fintype J] (h : ∀ i, up (P i)) :
    Fintype.card I = Fintype.card J ↔
      Function.Bijective (fun i => owner Q (m (.inl i))) := by
  refine ⟨fun he => ?_,fun hb => Fintype.card_congr (Equiv.ofBijective _ hb)⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun j => ?_,he⟩
  obtain ⟨d,hj,hn⟩ := some_descent Q j
  obtain ⟨d,rfl⟩ := m.surjective d
  rw [← hm] at hn
  obtain ⟨i,rfl⟩ := (descends h d).mpr hn
  exact ⟨i,hj⟩

theorem fixed (h : ∀ i, up (P i)) :
    (∀ d, marked d ↔ marked (m d)) ↔ ∀ j, up (Q j) := by
  constructor
  · intro ha j
    apply ascent
    intro e he
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp he
    let t : Dart Q := .inr ⟨j,k⟩
    have hn : ¬ marked t := by simp [t,marked]
    obtain ⟨d,hd⟩ := m.surjective t
    change (ends Q t).1 < (ends Q t).2
    rw [← hd,← hm]
    rw [← hd,← ha,descends h] at hn
    exact not_not.mp hn
  intro hq d
  rw [descends h,descends hq,hm]

omit hm in
theorem triangle :
    ∃ (P Q : Unit → Path (Fin 3)) (m : Dart P ≃ Dart Q),
      (∀ d, ends P d = ends Q (m d)) ∧ Acyclic P ∧ Acyclic Q ∧
      ¬ (∀ d, marked d ↔ marked (m d)) := by
  let P : Unit → Path (Fin 3) := fun _ => .step 0 (.step 1 (.last 2))
  let Q : Unit → Path (Fin 3) := fun _ => .step 1 (.step 2 (.last 0))
  let a : Dart P := .inl ()
  let b : Dart P := .inr ⟨(),⟨0,by decide⟩⟩
  let c : Dart P := .inr ⟨(),⟨1,by decide⟩⟩
  let m : Dart P ≃ Dart Q := (Equiv.swap a c).trans (Equiv.swap a b)
  refine ⟨P,Q,m,?_,⟨inferInstance,fun _ => ?_⟩,⟨LinearOrder.lift' (fun x => x + 2)
    (fun _ _ h => add_right_cancel h),fun _ => ?_⟩,?_⟩
  · rintro (⟨⟩|⟨⟨⟩,k⟩)
    · decide +revert
    change Fin 2 at k
    fin_cases k <;> decide +revert
  · decide +revert
  · decide +revert
  have ne : m a ≠ .inl () := by decide +revert
  intro h
  have hh := (h a).mp ⟨(),rfl⟩
  obtain ⟨⟨⟩,he⟩ := hh
  exact ne he

end UniqueShortestPaths.Shift
