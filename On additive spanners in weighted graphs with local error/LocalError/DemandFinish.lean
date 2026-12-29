import LocalError.DemandScans
import LocalError.PlusFour
namespace LocalError.Pairwise
open Finset Network DP Ordered SimpleGraph

def shrink (r : ℕ) := if r = 1 then 0 else (r+1)/2

theorem shrink_spec (r p : ℕ) (hr : 0 < r) (h : 128*p ≤ r^7) :
    p ≤ (shrink r)^7 ∧ 2*(shrink r)^2 ≤ r^2 := by
  by_cases h1 : r = 1
  · subst r
    exact ⟨by norm_num [shrink] at h ⊢; omega,by decide⟩
  rw [shrink,ite_eq_right h1]
  let t := (r+1)/2
  have h2 : r ≤ 2*t := by unfold t; omega
  have h3 : 2*t ≤ r+1 := by unfold t; omega
  refine ⟨?_,?_⟩
  · have h4 := h.trans (Nat.pow_le_pow_left h2 7)
    rw [mul_pow] at h4
    exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 128)
  · by_cases h4 : r = 2
    · subst r
      decide
    have h5 : 3 ≤ r := by omega
    change 2*t^2 ≤ r^2
    nlinarith [Nat.pow_le_pow_left h3 2, Nat.mul_le_mul h5 h5]


variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V} {w : Sym2 V → ℚ}

def stage (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (r : ℕ) : Pass V :=
  let n := Fintype.card V
  pass G vs w P (r^2) (r^3) (n/r^5) (n/r^4)

theorem stage_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (r : ℕ) (hp : P ≠ ∅) (h : P.card ≤ r^7) :
    let o := stage N.G vs w P r
    N.Valid o.edges ∧ o.edges.card ≤ 21235971 * (Fintype.card V*r^2) ∧
      o.residual ⊆ P ∧ 128*o.residual.card ≤ P.card ∧
      ∀ z ∈ P, z ∉ o.residual → N.Good o.edges z 4 := by
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hp)
  have hr : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    simp only [zero_pow (by decide : (7 : ℕ) ≠ 0)] at h
    omega
  obtain ⟨z,_⟩ := nonempty_iff_ne_empty.mpr hp
  have hn := Fintype.card_pos_iff.mpr (Nonempty.intro z.1)
  let n := Fintype.card V
  have he := (Nat.lt_mul_div_succ n (by positivity : 0 < r^5)).le
  have hm : P.card*(n/r^5) ≤ n*r^2 := by
    calc
      _ ≤ r^7*(n/r^5) := Nat.mul_le_mul_right _ h
      _ = r^5*(n/r^5)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
  refine pass_spec hv hw P (r^2) (r^3) (n/r^5) (n/r^4) hn ?_ ?_ hm ?_
  · rw [← Nat.mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  · rw [← Nat.mul_assoc,show r^3*r^2 = r^5 by ring]
    exact he
  · calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)


def finish (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) :
    ℕ → Finset (V × V) → ℕ → Output V
  | 0,_,_ => ⟨∅,0⟩
  | j+1,P,r =>
    if P = ∅ then ⟨∅,0⟩ else
    let o := stage G vs w P r
    let a := finish G vs w j o.residual (shrink r)
    ⟨o.edges ∪ a.edges,o.slots + a.slots⟩

theorem finish_spec (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (j : ℕ) (P : Finset (V × V)) (r : ℕ) (h : P.card ≤ r^7) (fuel : P.card < 128^j) :
    let o := finish N.G vs w j P r
    N.Spans P o.edges 4 ∧ o.edges.card ≤ 42471942 * (Fintype.card V*r^2) ∧
      o.slots ≤ j * ceiling (Fintype.card V) P.card := by
  induction j generalizing P r with
  | zero =>
    have hz : P = ∅ := card_eq_zero.mp (by simpa using fuel)
    subst P
    simp [finish,Spans,Valid]
  | succ j ih =>
    by_cases hz : P = ∅
    · subst P; simp [finish,Spans,Valid]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    have hr : 0 < r := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn] at h
      simp at h
      contradiction
    let o := stage N.G vs w P r
    let Q := o.residual
    let a := finish N.G vs w j Q (shrink r)
    obtain ⟨hv',hc,hsub,hq,hg⟩ := stage_spec hv hw P r hz h
    obtain ⟨ht,hs⟩ := shrink_spec r Q.card hr (hq.trans h)
    rw [pow_succ] at fuel
    change 128*Q.card ≤ P.card at hq
    obtain ⟨ha,hk,hb⟩ := ih Q (shrink r) ht (by omega)
    rw [finish,ite_eq_right hz]
    refine ⟨Network.join hv' ha hg,?_,?_⟩
    · have hh := Nat.mul_le_mul_left (Fintype.card V) hs
      rw [Nat.mul_left_comm] at hh
      apply (card_union_le o.edges a.edges).trans
      apply (Nat.add_le_add hc hk).trans
      omega
    · have hl : o.slots ≤ ceiling (Fintype.card V) P.card :=
        pass_slots _ hv hd _ _ _ _ _ _ (Nat.div_le_self _ _)
      have le : ceiling (Fintype.card V) Q.card ≤ ceiling (Fintype.card V) P.card := by
        unfold ceiling
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card hsub) le_rfl)) le_rfl
      rw [Nat.succ_mul,Nat.add_comm (j*_)]
      exact Nat.add_le_add hl (hb.trans (Nat.mul_le_mul_left _ le))
end LocalError.Pairwise
