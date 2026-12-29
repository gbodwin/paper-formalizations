import LocalError.ReadyTwo
namespace LocalError.TwoDP
open SimpleGraph Finset Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}
  {vs : List V} {w : Sym2 V → ℚ}

structure Result (V : Type) where
  edges : Finset (Sym2 V)
  targets : Finset V
  centers : Finset V
  bill : Bill

def assemble (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (d : ℕ) : Result V :=
  let H := seed G vs w d
  let S := P.image Prod.snd
  let xs := store vs S (peaks G vs w)
  let D := memo vs P (inspect w H xs)
  let (R,Q) := roots vs (fun z => (D z).large) d P.card d P
  let ys := store vs R (hops G vs w)
  let E := H ∪ Q.biUnion (fun z => (D z).paid) ∪ R.biUnion (firsts ys)
  ⟨E,S,R,(charge xs).plus (charge ys)⟩

variable [DecidableRel N.G.Adj]

theorem assemble_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (d : ℕ) (hd : 0 < d) (hp : P.card ≤ d^3) :
    let o := TwoDP.assemble N.G vs w P d
    N.Spans P o.edges 2 ∧ o.edges.card ≤ 8 * Fintype.card V * d ∧
      o.centers.card ≤ d := by
  let H := seed N.G vs w d
  let xs := store vs (P.image Prod.snd) (peaks N.G vs w)
  let D := memo vs P (inspect w H xs)
  let A := fun z => (D z).large
  let F := fun z => (D z).paid
  let T := fun t => (DP.tree N.G vs w t).edges
  let R := (roots vs A d P.card d P).1
  let Q := (roots vs A d P.card d P).2
  obtain ⟨hH,hsize,hL⟩ := seed_spec hv hw d
  have h (z) (hz : z ∈ P) : Ready N H d z (D z) := ready hv hw hL P z hz
  have hT (v) : N.Valid (T v) := (DP.tree_spec hv hw v).1
  have hn (v) := (DP.tree_spec hv hw v).2.1
  have hr (v) := (DP.tree_spec hv hw v).2.2
  obtain ⟨hR,hQ,hh,hq⟩ := cover_spec hv A P d
  let B := R.biUnion T
  let C := Q.biUnion F
  have hCvalid : N.Valid C := by
    intro e he
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp he
    exact (h z (hQ hz)).1 e hm
  have he : (TwoDP.assemble N.G vs w P d).edges = H ∪ C ∪ B := by
    change H ∪ C ∪ R.biUnion (firsts (store vs R (hops N.G vs w))) = _
    rw [firsts_eq hv]
  dsimp only
  rw [he]
  refine ⟨⟨(hH.union hCvalid).union (validUnion R hT),?_⟩,?_,hR⟩
  · intro z hz
    change N.Good _ z 2
    by_cases hzq : z ∈ Q
    · apply (h z hz).2.2.1.mono
      exact (union_subset_union (Subset.refl _) (inUnion F hzq)).trans (subset_union_left)
    obtain ⟨v,hv,ha⟩ := hh z hz hzq
    exact ((h z hz).2.2.2 v ha _ (hr v)).mono ((inUnion T hv).trans subset_union_right)
  have hB : B.card ≤ Fintype.card V * d := by
    apply (card_biUnion_le_card_mul R T (Fintype.card V) (fun v _ => hn v)).trans
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hR
  have hC : C.card ≤ 6 * (Fintype.card V * d) := by
    have hsum : d * C.card ≤ 6 * ∑ z ∈ Q, (A z).card := by
      apply (Nat.mul_le_mul_left d card_biUnion_le).trans
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun z hz => (h z (hQ hz)).2.1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
    calc
      d * d * C.card ≤ d * (6 * ∑ z ∈ Q, (A z).card) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hsum
      _ = 6 * (d * ∑ z ∈ Q, (A z).card) := by rw [Nat.mul_left_comm]
      _ ≤ 6 * (Fintype.card V * d^3) :=
        Nat.mul_le_mul_left _ (hq.trans (Nat.mul_le_mul_left _ hp))
      _ = _ := by ring
  have h1 := card_union_le H C
  have h2 := card_union_le (H ∪ C) B
  rw [Nat.mul_assoc 8]
  change H.card ≤ Fintype.card V * d at hsize
  change (H ∪ C ∪ B).card ≤ _
  omega

end LocalError.TwoDP
