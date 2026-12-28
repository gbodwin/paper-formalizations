import RestorableShortestPaths.CoreFrameVotes

/-!
# Recovering the actual outputs from the announcements

On every tape a processor accepts only incident edges. On a successful
tape its local bit is equal to the earlier verified bit, giving the same
undirected graph. On other tapes this definition still produces a
subgraph; no agreement with the earlier idealization is required.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

open Local

variable {n m σ c j D f b K : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)} {a : Notices n}
    {E : Finset (Arc (Fin n))}

def accepted (P : Neighbors n) (a : Notices n) : Finset (Arc (Fin n)) :=
  Finset.univ.filter fun e => e.1 ∈ P e.2 ∧ a e.2 e.1 = true

theorem accepted_known (hp : Input G P) (a : Notices n) : Known P a (accepted P a) := by
  intro x y
  simp only [acknowledge,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,graphOf,accepted,
    Finset.mem_filter,Finset.mem_univ,true_and,hp x y,hp y x]
  constructor
  · rintro ⟨ha,hv⟩
    refine ⟨fun he => G.loopless (he ▸ ha),?_⟩
    exact hv.elim (fun hh => Or.inr ⟨ha,hh⟩) (fun hh => Or.inl ⟨G.symm ha,hh⟩)
  · rintro ⟨_,⟨ha,hv⟩ | ⟨ha,hv⟩⟩
    · exact ⟨G.symm ha,Or.inr hv⟩
    · exact ⟨ha,Or.inl hv⟩

theorem accepted_sub (hp : Input G P) (a : Notices n) : Subgraph (graphOf (accepted P a)) G := by
  intro x y he
  exact (hp x y).mp (of_decide_eq_true
    (Bool.and_eq_true _ _ |>.mp ((accepted_known hp a x y).mpr he)).1)

theorem accepted_eq (hp : Input G P) (ha : Known P a E) :
    graphOf (accepted P a) = graphOf E :=
  Graph.ext (fun x y => ((accepted_known hp a x y).symm.trans (ha x y)))

theorem accepted_result (hp : Input G P) (ha : Known P a E) (he : Result G S f σ b K E) :
    Result G S f σ b K (accepted P a) := by
  unfold Result
  rw [accepted_eq hp ha]
  exact he

def zeroDelay (σ L : Nat) : Fin (delaySize σ L) := ⟨0,Nat.pow_pos (by decide)⟩

def received₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat) (S : Finset (Fin n))
    (z : Tape₂ n m c σ) : Notices n :=
  let net := setup P (distribute (ordered edge) z.1)
  wireNotice₂ net (distanceSize n (c+5)) j σ S (roots z.2.1)
    (target n c (root n σ 2)) (3*roundsLog n c) z.2.2 (zeroDelay _ _)

def received₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat) (S : Finset (Fin n))
    (z : Tape₃ n m c σ) : Notices n :=
  let net := setup P (distribute (ordered edge) z.1)
  let r := root n σ 8
  wireNotice₃ net (distanceSize n (c+5)) j σ (middle n σ r) S (roots z.2.1) (roots z.2.2.1)
    (target n c r) (target n c (r^2)) (3*roundsLog n c) z.2.2.2 (zeroDelay _ _)

theorem received₂_match {z : Tape₂ n m c σ} (h : Certified₂ G P edge j S z) :
    received₂ P edge j S z = final₂ P edge j S z :=
  wireNotice₂_match h.1 _

theorem received₃_match {z : Tape₃ n m c σ} (h : Certified₃ G P edge j S z) :
    received₃ P edge j S z = final₃ P edge j S z :=
  wireNotice₃_match h.1 h.2.1 _

theorem received₂_result (hp : Input G P) {z : Tape₂ n m c σ} (h : Certified₂ G P edge j S z) :
    Result G S 2 σ 2 edge₂ (accepted P (received₂ P edge j S z)) := by
  rw [received₂_match h]
  exact accepted_result hp (h.known hp) h.2

theorem received₃_result (hp : Input G P) {z : Tape₃ n m c σ} (h : Certified₃ G P edge j S z) :
    Result G S 3 σ 8 edge₃ (accepted P (received₃ P edge j S z)) := by
  rw [received₃_match h]
  exact accepted_result hp (h.known hp) h.2.2

end RestorableShortestPaths.Distributed.Truncated.Blocks
