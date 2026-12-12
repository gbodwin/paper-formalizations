import DirectedFlowCutGap.MeasuredRoundDraw

/-! Mapping a list before a defaulting draw can instead be done
on just the selected element. Preserve the default flag, the exact
unused tape, the offset, possible failure and the recorded fee. -/
namespace DirectedFlowCutGap.DefaultDrawProjection

open BinaryArithmetic (Bits value)
open MeasuredDefaultFamilySampler (draw)

abbrev Result (A : Type) := (A × Bool) × EncodedSolverBits.Tape

def project {A B : Type} (f : A → B) (out : Result A) : Result B :=
  ((f out.1.1,out.1.2),out.2)

private def lookup {A : Type} (size : ℕ) (get : Fin size → A)
    (positive : 0 < size) (tape : Bits) : Option (Result A) × ℕ :=
  let bound := BinaryNaturalView.encode size
  let trials := FairBitWords.width size
  let fuel := BinaryNaturalView.encode trials
  let nonempty : 0 < value bound.1 := (BinaryNaturalView.encode_value size).symm ▸ positive
  let reached := BinaryRejectionAttempt.run bound.1 nonempty fuel.1 tape
  let picked := reached.sample.map fun sample =>
    let observed := BinaryBoundedSampler.observe sample
    let index := Fin.cast (BinaryNaturalView.encode_value size) observed.value
    ((get index,observed.failed),(reached.rest,reached.used))
  (picked,bound.2+fuel.2+reached.steps+8+BinaryFamilySampler.listCharge size+3)

private theorem draw_lookup {A : Type} (xs : List A) (pos : 0 < xs.length) (tape : Bits) :
    draw xs pos tape = lookup xs.toArray.size (fun i => xs.toArray[i.val]) pos tape := by
  unfold draw lookup
  dsimp only
  rw [show FairBitWords.width xs.toArray.size = FairBitWords.width xs.length from
    congrArg _ List.size_toArray]

private theorem lookup_map {A B : Type} (f : A → B) (xs : Array A)
    (pos : 0 < xs.size) (tape : Bits) :
    lookup (xs.map f).size (fun i => (xs.map f)[i.val]) (by simpa using pos) tape =
      let result := lookup xs.size (fun i => xs[i.val]) pos tape
      (result.1.map (project f),result.2) := by
  have reindex {m n : ℕ} (h : m = n) (p : 0 < m) (g : Fin m → B) :
      lookup m g p tape = lookup n (fun i => g (Fin.cast h.symm i)) (h ▸ p) tape := by
    subst n
    rfl
  rw [reindex (Array.size_map (xs := xs) (f := f))]
  simp only [Fin.val_cast,Array.getElem_map]
  simp only [lookup,Option.map_map,Function.comp_def,project]

theorem draw_map {A B : Type} (f : A → B) (xs : List A) (pos : 0 < xs.length) (tape : Bits) :
    draw (xs.map f) (by simpa only [List.length_map] using pos) tape =
      let result := draw xs pos tape
      (result.1.map (project f),result.2) := by
  have reindex {us vs : Array B} (h : us = vs) (hp : 0 < us.size) :
      lookup us.size (fun i => us[i.val]) hp tape =
        lookup vs.size (fun i => vs[i.val]) (h ▸ hp) tape := by subst vs; rfl
  have arr : (xs.map f).toArray = xs.toArray.map f := by rw [List.map_toArray]
  rw [draw_lookup,draw_lookup,reindex arr]
  exact lookup_map f xs.toArray pos tape

end DirectedFlowCutGap.DefaultDrawProjection
