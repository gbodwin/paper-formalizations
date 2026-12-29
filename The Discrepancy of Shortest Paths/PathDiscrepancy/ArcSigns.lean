import PathDiscrepancy.ArcPaths

namespace PathDiscrepancy.Directed
open Finset Grid Ordered
variable {V : Type*} [DecidableEq V] [Fintype V]

def AllSigns (R V : Type*) [Field R] [LinearOrder R] [DecidableEq V] [Fintype V] (B : ℕ) :=
  ∃ (E : Finset (Arc V)) (w : Arc V → R) (T : V → V → List (Arc V)),
    (∀ e ∈ E, 0 < w e) ∧ (∀ x, (x,x) ∉ E) ∧
    (∀ x y, UniqueShortest E w x (T x y) y) ∧
    ∀ c : V → Bool, Fintype.card V * (univ : Finset (V × V)).card^2 ≤
      B * (RMS.squares (univ : Finset (V × V))
        (fun e => (vertices (T e.1 e.2) e.2).toFinset) univ c)^2

theorem transfer_signs {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : ℕ} (h : Leaves.AllSigns R V B) : AllSigns R V B := by
  obtain ⟨a,w,T,sys,noLoop,bound⟩ := h
  refine ⟨oriented a,fun e => w e.1 e.2,fun x y => pairs (T x y),
    fun e he => sys.pos _ _ (arc_iff.mp he),fun x hx => noLoop x (arc_iff.mp hx),
    fun x y => shortest_arcs sys.pos (sys.shortest x y),?_⟩
  have row (x y : V) : vertices (pairs (T x y)) y = T x y :=
    (to_arcs (sys.shortest x y).1).2
  simpa only [row] using bound

universe u
theorem ordinary_directed {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (ext : RMS.LarsenSpectral.{0,0,_} L) (sam : Sampling L) (m : ℕ) :
    ∃ (Z : Type u) (f : Fintype Z) (d : DecidableEq Z) (k : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card Z ∧ 512 ≤ k ∧ 2^k ≤ Fintype.card Z ∧ AllSigns L Z (512*rmsLoss k) := by
  obtain ⟨Z,f,d,k,l,b,c,h⟩ := Leaves.all_pairs_ordinary ext sam m
  exact ⟨Z,f,d,k,l,b,c,transfer_signs h⟩

end PathDiscrepancy.Directed
