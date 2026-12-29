import WriteAuxiliarySupply

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM PriceInput

/-- Two synchronized request tapes and the exact memory outside them. -/
structure RequestTapeWrites (before after : ℕ → ℕ) (tape mags : ℕ) (fields : List PackedField) : Prop where
  words : ListAt after tape (fieldsInput fields)
  magnitudes : ListAt after mags (fields.map PackedField.magnitude)
  frame : ∀ i, (i < tape ∨ tape+3*fields.length ≤ i) → (i < mags ∨ mags+fields.length ≤ i) →
    after i = before i

/-- Extend each buffer at its own frontier. Both earlier blocks survive. -/
theorem RequestTapeWrites.append {before mid after : ℕ → ℕ} {tape mags : ℕ}
    {first rest : List PackedField}
    (hFirst : RequestTapeWrites before mid tape mags first)
    (hRest : RequestTapeWrites mid after (tape+3*first.length) (mags+first.length) rest)
    (hSeparate : mags+first.length+rest.length ≤ tape) :
    RequestTapeWrites before after tape mags (first++rest) := by
  constructor
  · rw [fieldsInput,List.flatMap_append,listAt_append]
    have hLength : (first.flatMap PackedField.inputWords).length = 3*first.length := fieldsInput_length first
    rw [hLength]
    refine ⟨?_,hRest.words⟩
    intro i hi
    rw [hLength] at hi
    exact (hRest.frame (tape+i) (Or.inl (by omega)) (Or.inr (by omega))).trans
      (hFirst.words i (by simpa only [fieldsInput_length] using hi))
  · rw [List.map_append,listAt_append,List.length_map]
    refine ⟨?_,hRest.magnitudes⟩
    intro i hi
    rw [List.length_map] at hi
    exact (hRest.frame (mags+i) (Or.inl (by omega)) (Or.inl (by omega))).trans
      (hFirst.magnitudes i (by simpa only [List.length_map] using hi))
  · intro i ht hm
    rw [List.length_append] at ht hm
    exact (hRest.frame i (by omega) (by omega)).trans (hFirst.frame i (by omega) (by omega))

theorem rowFields_words {n : ℕ} (rows : List (BoundedArc n)) :
    fieldsInput (rows.flatMap splitRowFields) = splitRowTape rows := by
  simp [fieldsInput,splitRowTape,List.flatMap_assoc]

theorem rowFields_magnitudes {n : ℕ} (rows : List (BoundedArc n)) :
    (rows.flatMap splitRowFields).map PackedField.magnitude = rowMagnitudes rows :=
  List.map_flatMap

theorem rowFields_length {n : ℕ} (rows : List (BoundedArc n)) :
    (rows.flatMap splitRowFields).length = 5*rows.length := by
  rw [← rowMagnitudes_length rows,← rowFields_magnitudes,List.length_map]

end GreedyShortcuts.ChainCoverFlow.WordCodec
