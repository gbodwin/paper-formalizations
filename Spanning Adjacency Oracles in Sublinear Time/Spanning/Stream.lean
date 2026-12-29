import Spanning.Pairs

/-! Ordered realization of the samples, including the guarantee that the
dictionary contains a witness for each sampled off-cluster key. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V} {c : V → V}
  {r : Records V} {x y : V} {e : V × V}

theorem record_extends (G : Graph V) (m : Mode) (c : V → V) (r : Records V) (e : V × V) :
    r.dict ⊆ (record G m c r e).dict := by
  unfold record
  dsimp only
  split
  · exact Subset.rfl
  · exact subset_insert .. 

theorem build_extends (G : Graph V) (m : Mode) (c : V → V) (r : Records V)
    (es : List (V × V)) : r.dict ⊆ (es.foldl (record G m c) r).dict := by
  induction es generalizing r with
  | nil => exact Subset.rfl
  | cons e es ih => exact Subset.trans (record_extends ..) (ih _)

theorem scanned_three (G : Graph V) (c : V → V) (r : Records V)
    {es : List (V × V)} (mem : (x,y) ∈ es) (ne : c x ≠ c y) :
    (x,c y) ∈ (es.foldl (record G .three c) r).dict := by
  induction es generalizing r with
  | nil => contradiction
  | cons a es ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · apply build_extends G .three c (record G .three c r (x,y)) es
      simp only [record,Mode.key,Mode.seen,ne,false_or]
      split
      · exact of_decide_eq_true (by assumption)
      · exact mem_insert_self ..
    · exact ih _ later

variable [Fintype V]

noncomputable def stream (w : V → Finset V) :=
  (univ.biUnion fun v => (w v).image fun x => (v,x)).toList

theorem in_stream {w : V → Finset V} : (x,y) ∈ stream w ↔ y ∈ w x := by
  simp [stream]

theorem stream_ok {w : V → Finset V} {k : ℕ} (ok : w ∈ pool G k)
    (a : V × V) (ha : a ∈ stream w) : Link G a.1 a.2 := by
  have s := (mem_powersetCard.mp (Fintype.mem_piFinset.mp ok a.1)).1
  exact (mem_filter.mp (s (in_stream.mp ha))).2

theorem thin {w : V → Finset V} {D r : ℕ} (hit : HeavyHit G c D r w)
    (ne : c x ≠ c y) (absent : (x,c y) ∉ (build G .three c (stream w)).dict) :
    r*(fiber G c x (c y)).card < D := by
  by_contra! b
  obtain ⟨z,hz,h⟩ := not_disjoint_iff.mp (hit x (c y) b)
  have eq := (mem_filter.mp h).2
  apply absent
  rw [← eq]
  apply scanned_three _ _ _ (in_stream.mpr hz)
  rwa [eq]

end Spanning
