import Mathlib.Tactic.Ring
import LocalError.Demand
import LocalError.Cover

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V}

omit [Fintype V] in
theorem validUnion {I : Type} {A : I → Finset (Sym2 V)} (S : Finset I)
    (h : ∀ i, N.Valid (A i)) : N.Valid (S.biUnion A) := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact h i e hi

omit [Fintype V] in
theorem inUnion {I : Type} {i : I} {S : Finset I} (A : I → Finset (Sym2 V))
    (hi : i ∈ S) : A i ⊆ S.biUnion A := fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩

/-- Construct a +2 spanner. Each chosen root accounts for more than
p/d demands at the time it is chosen. Buy the outstanding paths in full. -/
theorem plusTwo (N : Network V) (P : Finset (V × V)) (d : ℕ) (hd : 0 < d)
    (hp : P.card ≤ d^3) :
    ∃ H, N.Spans P H 2 ∧ H.card ≤ 8 * Fintype.card V * d := by
  obtain ⟨H,hH,hsize,hL⟩ := N.initLight d
  choose A F hF hc hb ht using demand hL
  choose T hT hn hr using N.tree
  obtain ⟨R,Q,hR,_,hh,hq⟩ := cover A P d
  let B := R.biUnion T
  let C := Q.biUnion F
  refine ⟨H ∪ C ∪ B,⟨(hH.union (validUnion Q hF)).union (validUnion R hT),?_⟩,?_⟩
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
  omega

def cubeRootUp (p : ℕ) : ℕ := Nat.find (show ∃ k : ℕ, p ≤ k^3 from
  ⟨p+1,by exact le_trans (Nat.le_succ _) (by simpa using Nat.pow_le_pow_right (n := p+1) (by omega : 0 < p+1) (by decide : 1 ≤ 3))⟩)

theorem roundCube (p : ℕ) : p ≤ cubeRootUp p ^ 3 ∧ cubeRootUp p ^ 3 ≤ 8*p := by
  unfold cubeRootUp
  generalize_proofs h
  refine ⟨Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero => simp
  | succ k =>
    have hk : k^3 < p := Nat.lt_of_not_ge (Nat.find_min h (m := k) (by omega))
    by_cases hz : k = 0
    · subst k
      simp at hk ⊢
      omega
    calc
      (k+1)^3 ≤ (2*k)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*k^3 := by ring
      _ ≤ 8*p := Nat.mul_le_mul_left _ hk.le

/-- Theorem 1.3, integer-power form. Every shortest path supplies a valid
local benchmark, including when there are multiple minimum-cost paths. -/
theorem theorem13 (N : Network V) (P : Finset (V × V)) :
    ∃ H, N.Spans P H 2 ∧ H.card^3 ≤ 16^3 * (Fintype.card V)^3 * P.card := by
  by_cases h : P = ∅
  · subst P
    exact ⟨∅,by simp [Spans,Valid],by simp⟩
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨hd,hu⟩ := roundCube P.card
  have hd' : 0 < cubeRootUp P.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hd
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hd
    omega
  obtain ⟨H,hH,hh⟩ := N.plusTwo P _ hd' hd
  refine ⟨H,hH,?_⟩
  calc
    H.card^3 ≤ (8 * Fintype.card V * cubeRootUp P.card)^3 := Nat.pow_le_pow_left hh _
    _ = (8 * Fintype.card V)^3 * cubeRootUp P.card ^ 3 := mul_pow _ _ _
    _ ≤ (8 * Fintype.card V)^3 * (8 * P.card) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end LocalError.Network
