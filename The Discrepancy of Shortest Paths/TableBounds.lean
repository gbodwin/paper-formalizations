import PathDiscrepancy.BookEdge
import PathDiscrepancy.ArcUpper

/- Tables 1 and 2. A restriction can include edges unused by the table.
   For a simple planar digraph, use the standard Euler bound of six arcs
   per vertex, allowing antiparallel arcs. -/
namespace PathDiscrepancy.Entropy
open Ordered Finset
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {R : Type*} [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {a : V → V → Prop} {w : V → V → R} {K : ℕ}

theorem book_restricted (ext : Book.{u} K)
    (sym : ∀ x y, a x y → a y x) (ws : ∀ x y, w x y = w y x)
    (nn : NoNegative a w) (T : V → V → List V)
    (unique : ∀ x y, uniqueSimple a w x y (T x y)) (Y : Finset (Sym2 V)) :
    ∃ c : Sym2 V → Bool, ∀ x y,
      (linearAnswer Y (Edges.row (T x y)) c).natAbs^4 ≤
        coefficient (5*K*245760*64^5) * Fintype.card V := by
  obtain ⟨d,hd⟩ := resolve nn
  have geo : ∀ p ∈ pathSet T, Geodesic a d p := by
    intro p hp
    obtain ⟨x,y,rfl⟩ := (pathSet_iff _ _).mp hp
    obtain ⟨q,hq⟩ := hd.exists_path (s := x) (t := y) ⟨_,(unique x y).1⟩
    rw [← (hd.shortest nn hq).eq_of_unique (unique x y)]
    exact hd.geodesic hq
  obtain ⟨c,hc⟩ := fourth (discrete (from_book ext)) (P := pathSet T) (U := univ)
    (fun _ _ => subset_univ _) (fun p h => (geo p h).simple)
    (fun _ h _ k => symmetric_match (geo _ h) (geo _ k) sym (hd.sym ws))
    (Y ∩ Edges.ground (pathSet T)) inter_subset_right
  refine ⟨c,fun x y => ?_⟩
  have m := (pathSet_iff T (T x y)).mpr ⟨x,y,rfl⟩
  have inc : Edges.row (T x y) ⊆ Edges.ground (pathSet T) := subset_biUnion_of_mem Edges.row m
  simpa only [linearAnswer_eq,inter_assoc,inter_eq_right.mpr inc,card_univ] using hc _ m

open PathDiscrepancy.Directed
theorem sparse (ext : MatousekTwo.{u} K) (E : Finset (Arc V)) (d : Arc V → R)
    (π : V → V → List (Arc V)) (all : ∀ x y, UniqueShortest E d x (π x y) y)
    (size : E.card ≤ 6 * Fintype.card V) :
    herdiscFourthLE E (edgeRows π) (K*(6*Fintype.card V)) ∧
    RMS.Upper univ E (fun e : V × V => (π e.1 e.2).toFinset) (K*(6*Fintype.card V)) := by
  suffices h : herdiscFourthLE E (edgeRows π) (K*(6*Fintype.card V)) from
    ⟨h,RMS.upper_fourth univ (fun e : V × V => π e.1 e.2) h⟩
  intro Y sub
  obtain ⟨c,hc⟩ := (directed_one_six ext E d π all).2 Y sub
  exact ⟨c,fun q h => (hc q h).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ size))⟩

end PathDiscrepancy.Entropy
