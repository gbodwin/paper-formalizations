import DirectedFlowCutGap.BinaryFamilySampler

/-! The sampler may transform the selected cut after the draw, with
the original tape suffix and recorded sampler fee. -/
namespace DirectedFlowCutGap.BinaryFamilySampler

open FiniteDrawTrees (map bind)

private theorem map_compose {A B C : Type} (f : A → B) (g : B → C)
    (draw : FiniteDrawTrees.Tree A) : map g (map f draw) = map (g ∘ f) draw := by
  induction draw with
  | pure x => rfl
  | draw n positive next ih =>
      simp only [map, FiniteDrawTrees.bind, Function.comp_def] at ih ⊢
      exact congrArg (FiniteDrawTrees.Tree.draw n positive) (funext ih)

private def sampleAt {A : Type} (length : Nat) (get : Nat → Option A) (trials : Nat) :
    FiniteDrawTrees.Tree (Option A × Nat) :=
  if available : 0 < length then
    map (fun (i, paid) => (i.bind (fun j => get j.val), paid + listCharge length)) (index available trials)
  else .pure (none, listCharge length)

private theorem choose_list {A : Type} (xs : List A) (trials : Nat) :
    choose xs trials = sampleAt xs.length (fun i => xs[i]?) trials := by
  unfold choose sampleAt
  simp only [List.size_toArray, List.getElem?_toArray]
  rfl

theorem choose_map {A B : Type} (transform : A → B) (xs : List A) (trials : Nat) :
    choose (xs.map transform) trials =
      map (fun result : Option A × Nat => (result.1.map transform, result.2)) (choose xs trials) := by
  simp only [choose_list, List.length_map, List.getElem?_map]
  unfold sampleAt
  by_cases positive : 0 < xs.length
  · simp only [dite_eq_left positive, map_compose, Function.comp_def]
    apply congrArg (fun f => map f (index positive trials))
    funext result
    obtain ⟨i, paid⟩ := result
    cases i <;> rfl
  · simp only [dite_eq_right positive]
    rfl

def chooseAt {A : Type} {N : Nat} (item : Fin N → A) (trials : Nat) : FiniteDrawTrees.Tree (Option A × Nat) :=
  if positive : 0 < N then
    map (fun (position, paid) => (position.map item, paid + listCharge N)) (index positive trials)
  else .pure (none, listCharge N)

theorem chooseAt_eq {A : Type} {N : Nat} (item : Fin N → A) (trials : Nat) :
    chooseAt item trials = choose (List.ofFn item) trials := by
  rw [choose_list, List.length_ofFn]
  unfold chooseAt sampleAt
  by_cases positive : 0 < N
  · simp only [dite_eq_left positive]
    apply congrArg (fun f => map f (index positive trials))
    funext result
    obtain ⟨position, paid⟩ := result
    cases position with
    | none => rfl
    | some i => simp only [Option.map_some, Option.bind_some, List.getElem?_ofFn, dite_eq_left i.isLt]
  · simp only [dite_eq_right positive]

end DirectedFlowCutGap.BinaryFamilySampler
