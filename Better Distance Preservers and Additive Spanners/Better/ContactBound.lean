import Better.Purchases
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H J : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {x y : V} {n : ℕ} {P : Ledger V}

open Contact

noncomputable def finitePairs (G : SimpleGraph V) : Finset (V × V) := by
  classical exact univ.filter fun p => G.Reachable p.1 p.2

theorem finitePairs_mem {z u : V} : (z,u) ∈ finitePairs G ↔ G.Reachable z u := by
  classical simp [finitePairs]

theorem Initial.close_finite (I : Initial G H a b D E K F Q₀ Z) (P : Ledger V) :
    I.closePairs P ⊆ finitePairs G := by
  rintro ⟨z,u⟩ h
  obtain ⟨m,d,_⟩ := Initial.close_iff.mp h
  exact finitePairs_mem.mpr (SimpleGraph.edist_ne_top_iff_reachable.mp (by simp [d]))

/-- Reachable ordered pairs that do not yet have a route within four cluster diameters. -/
noncomputable def Initial.gap (I : Initial G H a b D E K F Q₀ Z) :=
  (finitePairs G).card - (I.closePairs (fun _ => ∅)).card

theorem Initial.gap_le (I : Initial G H a b D E K F Q₀ Z) :
    I.gap ≤ (Fintype.card V)^2 := by
  have cap := card_le_univ (finitePairs G)
  rw [Fintype.card_prod,← sq] at cap
  exact (Nat.sub_le _ _).trans cap

theorem Initial.zero_gap (I : Initial G H a b D E K F Q₀ Z)
    (fast : ∀ x y, H.edist x y ≤ G.edist x y + ↑(4*radiusCost b D : ℕ)) : I.gap = 0 := by
  apply Nat.sub_eq_zero_of_le
  apply card_le_card
  rintro ⟨z,u⟩ h
  obtain ⟨w,d⟩ := (finitePairs_mem.mp h).exists_walk_length_eq_edist
  exact Initial.close_iff.mpr ⟨_,d.symm,.real (by rw [Nat.cast_add,d]; exact fast _ _)⟩

namespace Contact
omit [Fintype V] in
theorem hits_le (S : Finset V) (L : List (Finset V)) : hits S L ≤ L.length := by
  induction L with
  | nil => simp [hits]
  | cons T L ih =>
    rw [hits,List.length_cons]
    split <;> omega

omit [Fintype V] in
theorem total_le (L : List (Finset V)) : 2*total L + L.length ≤ L.length^2 := by
  induction L with
  | nil => simp [total]
  | cons S L ih =>
    rw [total,List.length_cons]
    nlinarith [hits_le S L]
end Contact

namespace Sweep
variable {L : List (Finset V)}

theorem gap_bound (run : Sweep I P J L) (hb : 0 < b) (hz : 0 < Z) :
    L.length * (b^3*Z)^2 ≤ I.gap := by
  have cap := card_le_card (I.close_finite P)
  exact Nat.le_sub_of_add_le' ((run.count hb hz).trans cap)

/-- A sufficient test entirely before completion. -/
theorem small_gap (run : Sweep I P J L) (hb : 0 < b) (hz : 0 < Z)
    (few : I.gap^2 ≤ 2*(Fintype.card V*E^2)*(b^3*Z)^4) :
    total L ≤ Fintype.card V * E^2 := by
  have inc := (Nat.pow_le_pow_left (run.gap_bound hb hz) 2).trans few
  rw [mul_pow,← pow_mul] at inc
  have sqr := Nat.le_of_mul_le_mul_right inc (pow_pos (Nat.mul_pos (pow_pos hb 3) hz) 4)
  have h := total_le L
  omega

/-- Average, over actual failed queries only. The factor 8 comes from
the lower scale inequality. No bound on the maximum degree is used. -/
theorem sparse_contacts {I : Initial G H a b D E K F Q₀ (b^2*E)}
    (run : Sweep I P J L) (hb : 0 < b) (he : 0 < E)
    (bal : 8*Fintype.card V ≤ b^7*E^3)
    (avg : total L ≤ L.length * (8*b^3*E)) :
    total L ≤ Fintype.card V * E^2 := by
  have h := (run.gap_bound hb (Nat.mul_pos (pow_pos hb 2) he)).trans I.gap_le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos (pow_pos hb 3)
    (Nat.mul_pos (pow_pos hb 2) he)) 2)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ avg
    _ = L.length * (b^3*(b^2*E))^2 * (8*b^3*E) := by ring
    _ ≤ (Fintype.card V)^2 * (8*b^3*E) := Nat.mul_le_mul_right _ h
    _ = 8*Fintype.card V * (Fintype.card V*b^3*E) := by ring
    _ ≤ b^7*E^3 * (Fintype.card V*b^3*E) := Nat.mul_le_mul_right _ bal
    _ = _ := by ring

theorem edge_bound (run : Sweep I P J L) (he : 0 < E)
    (cheap : total L ≤ Fintype.card V * E^2) :
    J.edgeSet.ncard ≤ H.edgeSet.ncard + 2*Fintype.card V*E := by
  apply Nat.le_of_mul_le_mul_left _ he
  apply run.account.trans
  apply (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left E (reserve_bound E L))
    (E*H.edgeSet.ncard)) cheap).trans
  ring_nf
  exact le_rfl

theorem finish (run : Sweep I P J L) (he : 0 < E)
    (cheap : total L ≤ Fintype.card V * E^2) (doneP : ∀ x y, Ready I P x y) :
    Spans G J (ErrorBound b D F) ∧
    J.edgeSet.ncard ≤ (1+(K+2)*E)*(4^a*Fintype.card V) := by
  refine ⟨run.correct doneP,(run.edge_bound he cheap).trans ?_⟩
  have h := Nat.mul_le_mul_left (2*Fintype.card V*E)
    (show 1 ≤ 4^a by exact Nat.one_le_pow _ _ (by decide))
  rw [mul_one] at h
  exact (Nat.add_le_add I.size h).trans (by ring_nf; exact le_rfl)
end Sweep
end Better.Balls
