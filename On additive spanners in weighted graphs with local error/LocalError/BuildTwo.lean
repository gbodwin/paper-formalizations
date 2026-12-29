import LocalError.GreedyRoots
import LocalError.Purchase
namespace LocalError.Ordered
open Finset SimpleGraph Network
variable {V : Type} [DecidableEq V] [Fintype V]

def assemble (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (d : ℕ) : Finset (Sym2 V) :=
  let H := seed G vs w d
  let D := purchase G vs w H
  let (R,Q) := roots vs (fun z => (D z).1) d P.card d P
  H ∪ Q.biUnion (fun z => (D z).2) ∪ R.biUnion (rooted G vs w)

def degree (p : ℕ) : ℕ :=
  (chooseMin id ((List.range (p+1)).filter fun i => decide (p ≤ i^3))).getD 0

theorem degree_spec (p : ℕ) : degree p = cubeRootUp p := by
  have hp : p ≤ p^3 := by
    cases p with
    | zero => simp
    | succ k => simpa using Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 1 ≤ 3)
  have hl : cubeRootUp p ≤ p := by
    unfold cubeRootUp
    exact Nat.find_min' _ hp
  let l := (List.range (p+1)).filter fun i => decide (p ≤ i^3)
  have hm : cubeRootUp p ∈ l := List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le hl),decide_eq_true (roundCube p).1⟩
  change (chooseMin id l).getD 0 = _
  cases h : chooseMin id l with
  | none =>
    rw [(empty_iff ..).mp h] at hm
    contradiction
  | some q =>
    obtain ⟨hmin,a,b,he,_⟩ := first_min _ _ h
    have hq : q ∈ l := by rw [he];simp
    refine Nat.le_antisymm (hmin _ hm) ?_
    unfold cubeRootUp
    exact Nat.find_min' _ (of_decide_eq_true (List.mem_filter.mp hq).2)

def build (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) : Finset (Sym2 V) :=
  if P = ∅ then ∅ else assemble G vs w P (degree P.card)

variable {N : Network V} [DecidableRel N.G.Adj] {vs : List V} {w : Sym2 V → ℚ}

theorem assemble_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (d : ℕ) (hd : 0 < d) (hp : P.card ≤ d^3) :
    let J := assemble N.G vs w P d
    N.Spans P J 2 ∧ J.card ≤ 8 * Fintype.card V * d := by
  let H := seed N.G vs w d
  let A := fun z => (purchase N.G vs w H z).1
  let F := fun z => (purchase N.G vs w H z).2
  let T := rooted N.G vs w
  let R := (roots vs A d P.card d P).1
  let Q := (roots vs A d P.card d P).2
  obtain ⟨hH,hsize,hL⟩ := seed_spec hv hw d
  have hF (z) : N.Valid (F z) := (purchase_spec hv hw hL z).1
  have hc (z) : d * (F z).card ≤ 6*(A z).card := (purchase_spec hv hw hL z).2.1
  have hb (z) := (purchase_spec hv hw hL z).2.2.1
  have ht (z) := (purchase_spec hv hw hL z).2.2.2
  have hT (v) : N.Valid (T v) := (rooted_spec hv hw v).1
  have hn (v) := (rooted_spec hv hw v).2.1
  have hr (v) := (rooted_spec hv hw v).2.2
  obtain ⟨hR,_,hh,hq⟩ := cover_spec hv A P d
  let B := R.biUnion T
  let C := Q.biUnion F
  refine ⟨⟨(hH.union (validUnion Q hF)).union (validUnion R hT),?_⟩,?_⟩
  · intro z hz
    change N.Good _ z 2
    by_cases h : z ∈ Q
    · apply (hb z).mono
      exact (union_subset_union (Subset.refl _) (inUnion F h)).trans (subset_union_left)
    obtain ⟨v,hv,ha⟩ := hh z hz h
    exact (ht z v ha _ (hr v)).mono ((inUnion T hv).trans subset_union_right)
  have hB : B.card ≤ Fintype.card V * d := by
    apply (card_biUnion_le_card_mul R T (Fintype.card V) (fun v _ => hn v)).trans
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hR
  have hC : C.card ≤ 6 * (Fintype.card V * d) := by
    have hsum : d * C.card ≤ 6 * ∑ z ∈ Q, (A z).card := by
      apply (Nat.mul_le_mul_left d card_biUnion_le).trans
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun z _ => hc z)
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

/-- Theorem 1.3 for the deterministic construction with executable choices. -/
theorem build_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) :
    let J := build N.G vs w P
    N.Spans P J 2 ∧ J.card^3 ≤ 16^3 * (Fintype.card V)^3 * P.card := by
  by_cases h : P = ∅
  · subst P
    simp [build,Spans,Valid]
  rw [build,ite_eq_right h,degree_spec]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨hd,hu⟩ := roundCube P.card
  have hd' : 0 < cubeRootUp P.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hd
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hd
    omega
  obtain ⟨hH,hh⟩ := assemble_spec hv hw P _ hd' hd
  refine ⟨hH,(Nat.pow_le_pow_left hh 3).trans ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hu).trans (le_of_eq (by ring))
end LocalError.Ordered
