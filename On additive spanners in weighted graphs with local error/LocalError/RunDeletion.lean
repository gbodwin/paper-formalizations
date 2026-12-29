import LocalError.Screen

namespace LocalError.Network
open Scan Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {s t : V}
  {T H : Finset (Sym2 V)} {α : ℚ} {W : ℝ} {p : N.G.Walk s t}

theorem Short.edgeBound (hs : N.Short p) : p.edges.length < Fintype.card V := by
  rw [← hs.reduced,Walk.length_edges]
  exact p.bypass_isPath.length_lt

theorem executeDeletion (ht : N.UnitTree T) (inc : T ⊆ H)
    (ha : 0 < α) (ha' : α ≤ 1) (hwT : W ≤ Fintype.card V)
    (hs : N.Short p) (hw : ∀ e ∈ p.edges, N.w e ≤ W)
    (w : Sym2 V → ℚ) (keep : Sym2 V → Bool)
    (hcost : ∀ e ∈ p.edges, (w e : ℝ) = N.w e)
    (hkeep : ∀ e ∈ p.edges, keep e = decide (e ∉ H)) :
    let o := run w keep α p.edges
    let J := o.chosen.toFinset
    let q := (buy H p).card
    o.chosen.Nodup ∧ J ⊆ buy H p ∧ o.maxima + o.chosen.length = o.distances ∧
    2*o.distances ≤ q*(q+1) ∧
    Scan.charge p.edges o ≤ 3*p.edges.length + 2*(q*(q+1)) + q ∧
    Scan.charge p.edges o ≤ 2*Fintype.card V^2 + 4*Fintype.card V ∧
    N.weight (buy H p) ≤ (1+4*(α:ℝ))*N.weight J ∧
    ∃ (u : Sym2 V → V) (x : Sym2 V → ℝ),
      let X := J.biUnion (N.hopSet T α u)
      (∀ e ∈ buy H p, N.Start p e (u e) (x e)) ∧
      N.Delete u α (buy H p) J (2*o.distances) ∧
      (J : Set (Sym2 V)).PairwiseDisjoint (N.hopSet T α u) ∧
      (α:ℝ)*N.weight (buy H p)/10 ≤ (X.card:ℝ) ∧
      ∀ v ∈ X, N.Beside H p v (α*W) := by
  intro o J q
  obtain ⟨u,x,hplace,_,hall⟩ := longestFirst ht inc (α := α) (by exact_mod_cast ha)
    (by exact_mod_cast ha') hwT p hs hw
  let L := layout w keep 0 p.edges
  have hk : keys L = p.edges.filter (fun e => decide (e ∉ H)) :=
    (layout_keys ..).trans (List.filter_congr hkeep)
  have hr : rows L = buy H p := congrArg List.toFinset hk
  have hlen : L.length ≤ p.edges.length := by
    have he : (keys L).length = L.length := List.length_map _
    rw [← he,hk]
    exact List.length_filter_le _ _
  have hn : (keys L).Nodup := by rw [hk];exact hs.distinct.filter _
  have htag : ∀ a ∈ L, N.Tagged p u a := by
    refine tags hs hcost keep u x ?_
    intro e he hm
    rw [hkeep _ he] at hm
    exact hplace e (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he,hm⟩))
  obtain ⟨hd,hno,hwork⟩ := scan_refines hs ha.le _ L hlen hn htag
  rw [hr] at hd
  change N.Delete u α (buy H p) J (2*o.distances) at hd
  change o.chosen.Nodup at hno
  change o.maxima + o.chosen.length = o.distances at hwork
  obtain ⟨hc,hm,hdj,hx,hv⟩ := hall _ _ hd
  change 2*o.distances ≤ q*(q+1) at hc
  have hj : o.chosen.length ≤ q := (List.toFinset_card_of_nodup hno).symm.le.trans
    (card_le_card hd.sub)
  have hq : q ≤ p.edges.length := by
    change (buy H p).card ≤ _
    rw [← hr,rows_size hn]
    exact hlen
  have hcost' : Scan.charge p.edges o ≤ 3*p.edges.length + 2*(q*(q+1)) + q := by
    unfold Scan.charge
    omega
  refine ⟨hno,hd.sub,hwork,hc,hcost',?_,hm,u,x,hplace,hd,hdj,hx,hv⟩
  have hl := hs.edgeBound
  have hm' : q*(q+1) ≤ Fintype.card V^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hq.trans hl.le) (hq.trans_lt hl)
  omega
end LocalError.Network
