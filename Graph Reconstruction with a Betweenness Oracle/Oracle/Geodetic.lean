import Oracle.Boundary

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r s u v : V} {D : ℕ}

def induced (X : Finset V) (G : SimpleGraph V) (u v : V) := u ∈ X ∧ v ∈ X ∧ G.Adj u v

theorem Same.down (w : Same G H r X) (hs : s ∈ X) : Same G H s (desc G r X s) := by
  have eq : desc H r X s = desc G r X s := by
    ext v
    simp only [mem_desc]
    exact and_congr_right fun hv => (w.anc s hs v hv).symm
  exact ⟨claim17 w.left hs,eq ▸ claim17 w.right hs,fun t ht z hz =>
    w.localBet (mem_desc.mp hz).1 (mem_desc.mp hz).2 (mem_desc.mp ht).2 (mem_desc.mp ht).1⟩

theorem Same.upstream (w : Same G H r X) (hs : s ∈ X) (ne : s ≠ r) :
    Same G H r (X \ desc G r X s) := by
  have eq : desc H r X s = desc G r X s := by
    ext v
    simp only [mem_desc]
    exact and_congr_right fun hv => (w.anc s hs v hv).symm
  exact ⟨claim18 w.left ne,eq ▸ claim18 w.right ne,fun t ht z hz =>
    w.anc t (mem_sdiff.mp ht).1 z (mem_sdiff.mp hz).1⟩

theorem paste {L : Finset V} {m n k : ℕ} {P : SimpleGraph V → Prop}
    (_hL : L ⊆ X) (left : Learns P (induced L) m) (right : Learns P (induced (X \ L)) n)
    (cross : Learns P (fun H (a : ↥(X \ L)) => boundary L a H) k) :
    Learns P (induced X) (k+n+m) := by
  apply left.next
  intro G _
  apply (right.restrict (fun _ h => h.1)).next
  intro H _
  apply (cross.restrict (fun _ h => h.1.1)).post
  intro J p K q e
  have l : induced L J = induced L K := p.1.2.trans q.1.2.symm
  have b : induced (X \ L) J = induced (X \ L) K := p.2.trans q.2.symm
  have c (u v : V) (hu : u ∈ X \ L) (hv : v ∈ L) : J.Adj u v ↔ K.Adj u v := by
    simpa [boundary,hv] using iff_of_eq (congrFun (congrFun e ⟨u,hu⟩) v).symm
  funext u v
  refine propext (and_congr_right fun hu => and_congr_right fun hv => ?_)
  by_cases ul : u ∈ L
  · by_cases vl : v ∈ L
    · simpa [induced,ul,vl] using iff_of_eq (congrFun (congrFun l u) v)
    · rw [J.adj_comm,K.adj_comm]
      exact c _ _ (mem_sdiff.mpr ⟨hv,vl⟩) ul
  · by_cases vl : v ∈ L
    · exact c _ _ (mem_sdiff.mpr ⟨hu,ul⟩) vl
    · simpa [induced,hu,hv,ul,vl] using iff_of_eq (congrFun (congrFun b u) v)

theorem finish (S : Star G r X) (bd : Bound G D) (pos : 0 < D)
    (C k : ℕ) (cost : 2 + 3*D*(Nat.log 2 X.card+2) ≤ C)
    (fuel : rank (3*D) X.card ≤ k) :
    Learns (fun H => Same G H r X ∧ Geodetic H) (induced X) (X.card * C * k) := by
  induction k generalizing X r with
  | zero =>
    have y := card_pos.mpr (show X.Nonempty from ⟨_,S.root⟩)
    have l : 3*D ≤ 3*D * X.card / 2 ^ Nat.log 2 X.card :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ y.ne'))
    unfold rank at fuel
    omega
  | succ k ih =>
    by_cases sm : X.card ≤ 1
    · apply free (fun _ _ => False)
      intro H _
      funext u v
      exact propext ⟨False.elim,fun h => h.2.2.ne (card_le_one_iff.mp sm h.1 h.2.1)⟩
    obtain ⟨s,hs,lo,hi⟩ := lemma13 S bd pos
    let L := desc G r X s
    let R := X \ L
    have sub : L ⊆ X := filter_subset _ _
    have le := card_le_card sub
    have lp := card_pos.mpr (show L.Nonempty from ⟨_,(claim17 S hs).root⟩)
    change X.card ≤ 3*D*L.card at lo
    change 3*L.card ≤ X.card+2 at hi
    have ne : s ≠ r := by
      intro eq
      have h : X ⊆ L := fun z hz => mem_desc.mpr ⟨hz,eq.symm ▸ endpoint.mpr (S.reach hz)⟩
      have := card_le_card h
      omega
    have add : R.card + L.card = X.card := by
      have : R.card = X.card - L.card := card_sdiff_of_subset sub
      omega
    have recCost (n : ℕ) (h : n ≤ X.card) : 2 + 3*D*(Nat.log 2 n + 2) ≤ C :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.log_mono_right h) _)) _) cost
    have dec (n : ℕ) (hn : n < X.card) (cut : 3*D*n + X.card ≤ 3*D*X.card) :
        rank (3*D) n ≤ k := by
      have := dropRank (by omega : 0 < 3*D) (by omega) hn cut
      omega
    have l := ih (claim17 S hs) (recCost _ le) (dec L.card (by omega)
      (by nlinarith [Nat.mul_le_mul_left (3*D) (show 2*L.card ≤ X.card by omega)]))
    have b := ih (claim18 S ne) (recCost R.card (by omega)) (dec R.card (by omega) (by
      have : 3*D*(R.card + L.card) = 3*D*X.card := by rw [add]
      rw [Nat.mul_add] at this
      omega))
    apply Learns.weaken (k := R.card*C + R.card*C*k + L.card*C*k)
    · apply paste sub (l.restrict (fun _ h => ⟨h.1.down hs,h.2⟩))
        (b.restrict (fun _ h => ⟨h.1.upstream hs ne,h.2⟩))
      apply batch R (fun H v => boundary L v H)
      intro v hv
      obtain ⟨hx,nh⟩ := mem_sdiff.mp hv
      apply ((lemma33 S bd pos hx hs).weaken cost).restrict
      exact fun H h => ⟨h.1,h.2,fun e => nh (mem_desc.mpr
        ⟨hx,(h.1.anc s hs v hx).mpr e⟩)⟩
    · rw [← add]; nlinarith

end
end Oracle
