import DirectedFlowCutGap.LocalReachWidth

/-! Translate the width hypothesis without rationalizing the weights. -/
namespace DirectedFlowCutGap.PriceWidthTransfer
open BinaryFractionalWalkOracle (Adjacency graph)
open ForbiddenReach (keep Covers)
open RationalExactEdgeOracle (Edge)
open ForbiddenReduction (reduce reduce_spec)
open LocalReachWidth (Width Strict)
open ProtectedForest (Goes)
open ForbiddenComponents (compose)
open ReducedPriceCertificate (banned inspect)
open RationalEdgeThresholds (Weights)
variable {n : ℕ}

theorem represent (G : Digraph (Fin n)) : ∃ A : Adjacency n, graph A = G := by
  classical
  refine ⟨Vector.ofFn (fun s => Vector.ofFn fun t => decide (G.Adj s t)),?_⟩
  ext s t
  change (Vector.ofFn (fun i => Vector.ofFn fun j => decide (G.Adj i j)))[s.val][t.val] = true ↔ _
  simp

theorem sparse {G : Digraph (Fin n)} {B : Finset (Edge n)} {d : ℕ}
    (thin : Width (keep G B) d) (two : 2 ≤ d) :
    ∃ C ⊆ B, C.card ≤ d*n ∧ Covers G B C := by
  obtain ⟨A,rfl⟩ := represent G
  obtain ⟨sub,cover⟩ := reduce_spec A B
  exact ⟨reduce A B,sub.trans Finset.inter_subset_left,LocalReachWidth.bound thin two,cover⟩

theorem no_strict {F : Digraph (Fin n)}
    (back : ∀ s t, F.Adj s t → Goes F t s) {s t : Fin n} (st : Goes F s t) :
    Goes F t s := by
  obtain ⟨w⟩ := st
  induction w with
  | refl => exact ⟨.refl _⟩
  | cons arc _ ih => exact compose ih (back _ _ arc)

theorem returns {F : Digraph (Fin n)}
    (back : ∀ s t, F.Adj s t → Goes F t s) (d : ℕ) : Width F d := by
  intro s S strict _
  have empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun t member =>
    (strict t member).2 (no_strict back (strict t member).1)
  rw [empty,Finset.card_empty]
  exact Nat.zero_le _

theorem comparable {F : Digraph (Fin n)}
    (total : ∀ s x y, Strict F s x → Strict F s y → Goes F x y ∨ Goes F y x) :
    Width F 2 := by
  intro s S strict anti
  have one : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    by_contra h
    rcases total s x y (strict x hx) (strict y hy) with left|right
    · exact anti x hx y hy h left
    · exact anti y hy x hx (Ne.symm h) right
  exact one.trans (by decide)

theorem accepts (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (thin : Width (keep (graph A) (banned A w)) 2) :
    (inspect A w).accepted = true :=
  ReducedPriceCertificate.of_size pos (LocalReachWidth.bound thin le_rfl)

end DirectedFlowCutGap.PriceWidthTransfer
