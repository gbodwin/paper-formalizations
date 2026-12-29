import Spanning.BucketLaw

namespace Spanning.Multi
open Finset Color
variable {n l r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {z : Choices n}

noncomputable def records (G : Graph (Vertex n)) (l r j : ℕ) (z : Choices n) :=
  if z.2 ∈ pool G (2*r*j) then keptStream z.2 (live G l j z.1) else []

theorem records_ok (G : Graph (Vertex n)) (l r j : ℕ) (z : Choices n) :
    ∀ e ∈ records G l r j z, Link G e.1 e.2 := by
  unfold records
  split
  · rename_i h
    exact kept_ok h _
  · simp

noncomputable def bucket (G : Graph (Vertex n)) (m : Mode) (l r j : ℕ) (z : Choices n) :=
  table G m (excluded l j) z.1 (records G l r j z) (records_ok G l r j z)

theorem absent {V : Type} [DecidableEq V] [Fintype V] {g : Graph V}
    {F : Finset V} {w : V → ℕ} {v : V} {s : ℕ}
    (cw : w ∈ words V (range l)) (hv : v ∈ F) (a : assign g (range (l-s)) w v = none) :
    w ∈ unclustered g F l s :=
  mem_filter.mpr ⟨cw,v,hv,a⟩

theorem ready (leg : z ∈ space G l r j) (ok : z ∉ bad G m l r j)
    (v : Vertex n) (big : l ≤ deg G v) :
    (bucket G m l r j z).assigned v = true := by
  have u := (trials_safe leg ok).1
  have h : assign G (excluded l j) z.1 v ≠ none := by
    intro e
    apply u
    apply mem_union_left
    exact absent (v := v) (mem_product.mp leg).1
      (mem_filter.mpr ⟨mem_univ _,big.trans (deg_le _ _)⟩) e
  exact Option.isSome_iff_ne_none.mpr h

theorem selected {F : Finset ℕ} {w : Vertex n → ℕ} {v : Vertex n}
    (h : (assign G F w v).isSome = true) : label G F w v ∈ chosen F w := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold label
  rw [assign] at h ⊢
  split
  · exact (by assumption : w v ∉ F)
  · rename_i a
    rw [ite_eq_right a] at h
    cases e : pick G F w v univ.toList with
    | none => rw [e] at h; contradiction
    | some x => exact (pick_some e).1

theorem one_size (s : Simple G) (leg : z ∈ space G l r j) (ok : z ∉ bad G m l r j) :
    let A := chosen (excluded l j) z.1
    let t := bucket G m l r j z
    r*(t.output l).card ≤ r*(n+(boxes m A).card)+(boxes m A).card*l := by
  intro A t
  have w := (mem_product.mp leg).2
  apply Table.output_size (w := z.2) s
  · exact fun _ h => selected h
  · simp only [t,bucket,table,records,ite_eq_left w]
    rfl
  · classical
    exact Classical.byContradiction fun no => (trials_safe leg ok).2 (mem_filter.mpr ⟨w,no⟩)

end Spanning.Multi
