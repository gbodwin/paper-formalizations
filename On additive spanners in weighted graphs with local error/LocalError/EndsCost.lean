import LocalError.DemandCharge
import LocalError.TwoCompletion
import LocalError.Trim

namespace LocalError.Finish
open Finset SimpleGraph Network LocalError.Pairwise
abbrev Edges (V : Type) := Finset (Sym2 V)
def base (six : Bool) : ℕ := if six then 6 else 2
def scale (six : Bool) (d : ℕ) := if six then d^2 else d
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {N : Network V}
    {H : Edges V} {s t : V} {d R : ℕ} {ε W : ℝ}

/-- Freeze missing sets at the seed. Both cuts are executable and deterministic. -/
def divide (H : Edges V) (p : G.Walk s t) (m : ℕ) : Edges V × Edges V :=
  if (p.edges.filter (fun e => decide (e ∉ H))).length ≤ 2*m then (pay H p,∅) else
  let C := Pairwise.splitAt H p m
  let D := Pairwise.splitAt H C.rest.reverse m
  (pay H C.front ∪ pay H D.front.reverse,pay H D.rest.reverse)

theorem buy_eq (p : N.G.Walk s t) {K : Edges V} (inc : H ⊆ K) :
    K ∪ pay H p = K ∪ buy K p := by
  ext e
  by_cases he : e ∈ K
  · simp [he]
  have hn : e ∉ H := fun h => he (inc h)
  simp [pay,buy,he,hn]

variable [Fintype V]

theorem divide_spec (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) (m : ℕ) (six : Bool)
    (he : 0 ≤ ε) (hw0 : 0 ≤ W) (hR : 8 ≤ R*ε) :
    let D := divide H p m
    let b := N.cost p + (base six+ε)*W
    N.Valid D.1 ∧ D.1.card ≤ 2*m ∧
      ∀ K, H ⊆ K → D.1 ⊆ K → N.Valid K → ¬ N.Route K s t b →
        N.Valid (K ∪ D.2) ∧ N.Pays K (K ∪ D.2) (scale six d*(m+1)) R ε W ∧
          N.Route (K ∪ D.2) s t b := by
  unfold divide
  split
  next h =>
    refine ⟨buy_valid p,(buy_card p).trans h,?_⟩
    intro K inc hk _ bad
    exact (bad ⟨p,buy_uses _ inc hk,le_add_of_nonneg_right (mul_nonneg (by positivity) hw0)⟩).elim
  next h =>
    have hm : 2*m < missing H p := lt_of_not_ge h
    have hc := split_spec H p m (by omega)
    generalize Pairwise.splitAt H p m = C at hc ⊢
    obtain ⟨u,l,q⟩ := C
    obtain ⟨hp,hl,f,hf,ef,wf⟩ := hc
    change p = l.append q at hp
    change missing H l = m at hl
    subst p
    rw [missing_append] at hm
    dsimp only
    have hx := split_spec H q.reverse m (by rw [missing_reverse];omega)
    generalize Pairwise.splitAt H q.reverse m = D at hx ⊢
    obtain ⟨v,r,g⟩ := D
    obtain ⟨hq,hr,z,hz,ez,wz⟩ := hx
    change q.reverse = r.append g at hq
    change missing H r = m at hr
    have hsp := Short.left l q hs
    have hsq := Short.right l q hs
    have hsr := Short.left r g (hq ▸ hsq.reverse : N.Short (r.append g))
    have wq (e : Sym2 V) (he : e ∈ q.reverse.edges) : N.w e ≤ W := by
      apply hw
      simp only [Walk.edges_append,List.mem_append]
      exact Or.inr (by simpa using he)
    refine ⟨(buy_valid l).union (buy_valid r.reverse),?_,?_⟩
    · apply (card_union_le _ _).trans
      apply (Nat.add_le_add (buy_card l) (buy_card r.reverse)).trans
      rw [hl,missing_reverse,hr]
      omega
    intro K inc hF hv bad
    dsimp only at bad ⊢
    rw [buy_eq g.reverse inc]
    let J := K ∪ buy K g.reverse
    have sub : K ⊆ J := subset_union_left
    have hleft := buy_uses l inc (subset_union_left.trans hF)
    have hright := buy_uses r.reverse inc (subset_union_right.trans hF)
    have paid : Uses J g.reverse := buy_uses _ sub subset_union_right
    have eq : q = g.reverse.append r.reverse := by simpa using congrArg Walk.reverse hq
    rw [eq] at hs bad hw wf ⊢
    refine ⟨hv.union (buy_valid _),?_,?_⟩
    · have hmid (e) (h : e ∈ g.reverse.edges) := hw e (by
        simp only [Walk.edges_append,List.mem_append]; exact Or.inr (Or.inl h))
      have hcost : J.card ≤ K.card + missing K g.reverse :=
        (card_union_le _ _).trans (Nat.add_le_add_left (buy_card _) _)
      have hmul := Nat.mul_le_mul_left (scale six d*(m+1)) hcost
      rw [Nat.mul_add _ K.card] at hmul
      change N.Pays K J _ _ _ _
      unfold Pays
      cases six
      · obtain ⟨A,hA,ha⟩ := alongCount l hsp H
        obtain ⟨B,hB,hb⟩ := alongCount r.reverse hsr.reverse H
        rw [hl] at hA
        rw [missing_reverse,hr] at hB
        simp only [base,scale,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] at bad hmul ⊢
        have := chargeTwo l g.reverse r.reverse hs hleft paid hright sub (L.mono inc) hmid
          A B hA hB ha hb he hw0 hR bad
        omega
      · obtain ⟨A,hA,ha⟩ := endSet L l hsp (fun e he => hw e (by simp [he])) ⟨f,hf,ef,hw _ wf⟩
        obtain ⟨B,hB,hb⟩ := endSet L r hsr
          (fun e he => wq e (by rw [hq];simp [he])) ⟨z,hz,ez,wq _ wz⟩
        rw [hl] at hA
        rw [hr] at hB
        simp only [base,scale,↓reduceIte,Nat.cast_ofNat] at bad hmul ⊢
        have := charge l g.reverse r.reverse hs hleft paid hright sub (L.mono inc) hmid
          A B hA hB (fun a h => (ha a h).mono inc) (fun b h => (hb b h).reverse.mono inc)
          he hw0 hR bad
        omega
    · refine ⟨_,(uses_append _ _).mpr ⟨hleft.mono sub,
        (uses_append _ _).mpr ⟨paid,hright.mono sub⟩⟩,?_⟩
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hw0)

end LocalError.Finish
