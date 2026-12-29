import Spanning.KCascade

namespace Spanning.CertRead
open Finset Sampling Sampling.Machine State Memory Memory.Bounds
variable {n L k : ℕ} {I : Input n} {ds : List (RAM.Local n)}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

def Good (I : Input n) (ε : K) (k : ℕ) (ds : List (RAM.Local n)) :=
  ds.length = k ∧ (∀ d ∈ ds, RAM.Readable d) ∧
  ∃ G, Certificate I.graph G k ∧ (G.card : K) ≤ k*((1+ε)*n) ∧
    Adjacency.Answers (reader n) ds I G

theorem Linked.readable {ss} (h : Linked n ds ss) : ∀ d ∈ ds, RAM.Readable d := by
  induction h with
  | nil => simp
  | cons ok _ _ ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | hd
    · exact ok
    · exact ih d hd

omit [FloorSemiring K] [IsStrictOrderedRing K] in
theorem quality {zs : List (RunState (Vertex n))}
    (h : Linked n ds (zs.reverse.map RunState.cur)) (ok : successK I.graph ε L k zs) :
    Good I ε k ds := by
  have eq : answers I.graph (zs.reverse.map RunState.cur) =
      answers I.graph (zs.map RunState.cur) := by
    ext e
    simp [List.map_reverse]
  have a := h.answers I
  rw [eq] at a
  exact ⟨by rw [h.count,List.length_map,List.length_reverse,ok.1],h.readable,
    _,ok.2.1,by simpa [Vertex] using ok.2.2.1,a⟩

open Classical in
/-- Arbitrary ε with a cap, with ideal samples at each live call.
This assertion concerns accuracy and the k-way decoder only. -/
theorem ideal_readers (I : Input n) (o : Order n) (k : ℕ) (hn : 2 ≤ n) (ep : 0 < ε) :
    let L := Nat.clog 2 n
    let η := min ε (1/2)
    Dice.prob (fun ds => ¬Good I ε k ds)
      (build I o L (factor η L) (L*99) k 0 []) * ((n^97 : ℕ) : ℚ) ≤ k := by
  intro L η
  have h := limits_for hn ep
  have t := exact_build h I o (factor η L) (L*99) k
  have e : Fintype.card (Vertex n) = n := Fintype.card_fin _
  have bound := lemma_2_9_capped I.graph k (e.symm ▸ hn) ep
  simp only [e] at bound
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) bound
  exact t.transfer _ _ (fun _ _ r bad good => bad (quality r good))

end Spanning.CertRead
