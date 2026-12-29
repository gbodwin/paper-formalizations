import BodwinFlics.Split
import BodwinFlics.Core
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! §2.1. A finite regularization with explicit constants. Start from
d^r vertices and the extremal number of edges for girth above 2r.
The output has degree in [a,d] everywhere and at most 5 d^r vertices. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {a d n r : ℕ}

theorem copies_count (G : SimpleGraph V) (d : ℕ) :
    Fintype.card (Copies G d)*d ≤ 2*G.edgeFinset.card + Fintype.card V*d := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp only [Copies, Fintype.card_sigma, Parts,Fintype.card_fin,replicas,card_neighborSet_eq_degree]
  rw [sum_mul]
  have hh := sum_le_sum (s := (univ : Finset V)) (fun u _ =>
    show (G.degree u / d + 1)*d ≤ G.degree u + d by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  simpa [sum_add_distrib] using hh

theorem moore_at_power [DecidableEq V] (G : SimpleGraph V) (hr : 1 ≤ r)
    (hn : Fintype.card V ≤ d^r) (hg : HighGirth G (2*r)) :
    G.edgeFinset.card ≤ 2*d*(d^r) := by
  have hh := moore_edge_bound G r hr hg
  apply le_of_pow_le_pow_left₀ (show r ≠ 0 by omega) (Nat.zero_le _)
  calc
    _ ≤ 2^r * (d^r)^(r+1) := hh.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    _ = (2*d*d^r)^r := by rw [pow_succ,mul_pow,mul_pow]; ring

theorem overFin_regular (G : SimpleGraph V) (hc : ∃ b, TwoColored G b)
    (hg : HighGirth G (2*r+1)) (hdeg : ∀ u, a ≤ G.degree u ∧ G.degree u ≤ d)
    (hsize : Fintype.card V ≤ 5*n) (he : a*n ≤ G.edgeFinset.card) :
    ∃ m ≤ 5*n, ∃ F : SimpleGraph (Fin m), (∃ b, TwoColored F b) ∧
      HighGirth F (2*r+1) ∧ (∀ u, a ≤ F.degree u ∧ F.degree u ≤ d) ∧
      a*n ≤ F.edgeFinset.card := by
  let m := Fintype.card V
  let F := G.overFin (show Fintype.card V = m from rfl)
  let i : G ≃g F := G.overFinIso rfl
  obtain ⟨b,hb⟩ := hc
  refine ⟨m,hsize,F,⟨b ∘ i.symm,?_⟩,?_,?_,by rw [← i.card_edgeFinset_eq]; exact he⟩
  · exact fun _ _ h => hb (i.symm.map_rel_iff.mpr h)
  · intro a p hp
    simpa using hg (i.symm a) (p.map i.symm.toHom) (hp.map i.symm.injective)
  · intro v
    rw [← i.symm.degree_eq v]
    exact hdeg _

set_option maxHeartbeats 650000 in
theorem regularize (hr : 1 ≤ r) (hd : 0 < d) (ha : 2*a ≤ d)
    (he : 4*(a*d^r) ≤ extremalEdges (d^r) (2*r)) :
    ∃ m ≤ 5*d^r, ∃ F : SimpleGraph (Fin m), (∃ b, TwoColored F b) ∧
      HighGirth F (2*r+1) ∧ (∀ u, a ≤ F.degree u ∧ F.degree u ≤ d) ∧
      a*d^r ≤ F.edgeFinset.card := by
  obtain ⟨G,hG,hmax⟩ := attaining_girth (d^r) r
  obtain ⟨H,⟨b,hcol⟩,hH,hcut⟩ := dense_cut G hG
  obtain ⟨U,hU,hmin⟩ := retained_core H a
  let J := H.induce (↑U : Set (Fin (d^r)))
  have hg : HighGirth J (2*r+1) := hH.induce _
  have hh : HighGirth J (2*r) := fun x p hp => Nat.lt_of_succ_lt (hg x p hp)
  have hl : a*d^r ≤ J.edgeFinset.card := by
    rw [Fintype.card_fin] at hU
    change H.edgeFinset.card ≤ J.edgeFinset.card + a*d^r at hU
    omega
  have hsmall : Fintype.card (↑U : Set (Fin (d^r))) ≤ d^r := by
    rw [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset]
    simpa using card_le_univ U
  have hhi := moore_at_power J hr hsmall hh
  have hsize : Fintype.card (Copies J d) ≤ 5*d^r := by
    apply Nat.le_of_mul_le_mul_right _ hd
    apply (copies_count J d).trans
    nlinarith [Nat.mul_le_mul_right d hsmall]
  have hb : TwoColored (splitGraph J d) (fun x => b x.1.val) := by
    intro x y hxy
    exact hcol ((forgetCopy J d).map_rel hxy)
  exact overFin_regular _ ⟨_,hb⟩ (split_girth J d hg) (split_degree J d hd ha hmin)
    hsize (by rw [split_edge_count]; exact hl)

end BodwinFlics
