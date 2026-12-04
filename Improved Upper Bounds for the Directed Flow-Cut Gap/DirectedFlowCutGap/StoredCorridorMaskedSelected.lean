import DirectedFlowCutGap.BinaryFamilySampler
import DirectedFlowCutGap.StoredCorridorCutMask

namespace DirectedFlowCutGap.StoredCorridorMaskedSelected

open BinaryArithmetic (Bits)
open StoredCorridorCutMask (Mask toCut)
open RationalExactEdgeOracle (Edge)
open EncodedSolverBits (Tape)

private theorem tree_map_comp {A B C : Type} (f : A → B) (g : B → C)
    (tree : FiniteDrawTrees.Tree A) :
    FiniteDrawTrees.map g (FiniteDrawTrees.map f tree) =
      FiniteDrawTrees.map (g ∘ f) tree := by
  induction tree with
  | pure a => rfl
  | draw n positive next ih =>
    change FiniteDrawTrees.Tree.draw n positive
        (fun i => FiniteDrawTrees.map g (FiniteDrawTrees.map f (next i))) =
      FiniteDrawTrees.Tree.draw n positive (fun i => FiniteDrawTrees.map (g ∘ f) (next i))
    exact congrArg (FiniteDrawTrees.Tree.draw n positive) (funext ih)

private theorem choose_length {A : Type} (xs : List A) (trials : ℕ) {length : ℕ}
    (size : xs.length = length) :
    BinaryFamilySampler.choose xs trials =
      if positive : 0 < length then
        FiniteDrawTrees.map (fun (i, paid) => (i.bind (fun j => xs[j.val]?),
          paid + BinaryFamilySampler.listCharge length)) (BinaryFamilySampler.index positive trials)
      else FiniteDrawTrees.Tree.pure (none, BinaryFamilySampler.listCharge length) := by
  subst length
  simp only [BinaryFamilySampler.choose, List.getElem?_toArray]
  rw [List.size_toArray]

private theorem choose_map {A B : Type} (project : A → B) (xs : List A) (trials : ℕ) :
    BinaryFamilySampler.choose (xs.map project) trials =
      FiniteDrawTrees.map (fun result => (result.1.map project, result.2))
        (BinaryFamilySampler.choose xs trials) := by
  rw [choose_length (xs.map project) trials (List.length_map project), choose_length xs trials rfl]
  split
  · rename_i positive
    rw [tree_map_comp]
    let getMapped (r : Option (Fin xs.length) × ℕ) : Option B × ℕ :=
      (r.1.bind (fun j => (xs.map project)[j.val]?), r.2 + BinaryFamilySampler.listCharge xs.length)
    let getThenMap (r : Option (Fin xs.length) × ℕ) : Option B × ℕ :=
      ((r.1.bind (fun j => xs[j.val]?)).map project, r.2 + BinaryFamilySampler.listCharge xs.length)
    have pointwise (result : Option (Fin xs.length) × ℕ) : getMapped result = getThenMap result := by
      obtain ⟨index, paid⟩ := result
      cases index with
      | none => rfl
      | some i =>
        simp only [getMapped, getThenMap, Option.bind_some, List.getElem?_map]
    exact congrArg (fun action => FiniteDrawTrees.map action (BinaryFamilySampler.index positive trials))
      (funext pointwise)
  · rfl

/-- Interpret the sampler on the mask list and convert only its selected cut. -/
def drawMasks {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) :
    Option ((Option (Finset (Edge n)) × ℕ) × Tape) :=
  (EncodedSolverBits.run (BinaryFamilySampler.choose masks trials) tape).map
    (fun ((mask, paid), remaining) => ((mask.map toCut, paid), remaining))

theorem drawMasks_refines {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) :
    drawMasks masks trials tape =
      EncodedSolverBits.run (BinaryFamilySampler.choose (masks.map toCut) trials) tape := by
  rw [choose_map, EncodedSolverBits.run_map]
  rfl

end DirectedFlowCutGap.StoredCorridorMaskedSelected
