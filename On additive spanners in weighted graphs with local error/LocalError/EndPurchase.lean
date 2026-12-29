import LocalError.TakeMissing
import LocalError.PeakRoute
namespace LocalError.Pairwise
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {N : Network V}
  {s t : V} {H : Finset (Sym2 V)} {w : Sym2 V → ℚ} {d : ℕ}

structure Plan (V : Type) where
  paid : Finset (Sym2 V)
  large : Finset V
  left : Finset V
  right : Finset V

def pay (H : Finset (Sym2 V)) (p : G.Walk s t) :=
  (p.edges.filter (fun e => decide (e ∉ H))).toFinset

def ends [DecidableRel G.Adj] (w : Sym2 V → ℚ) (H : Finset (Sym2 V)) (W : ℚ)
    (p : G.Walk s t) (m : ℕ) : Plan V :=
  let C := splitAt H p m
  let D := splitAt H C.rest.reverse m
  ⟨pay H C.front ∪ pay H D.front.reverse,∅,
    nearSet w H W C.front,nearSet w H W D.front⟩

variable [DecidableRel N.G.Adj]

theorem end_spec (hw : ∀ e, (w e : ℝ) = N.w e) (L : N.Light d H)
    (p : N.G.Walk s t) (hs : N.Short p) (W : ℚ)
    (hW : ∀ e ∈ p.edges, N.w e ≤ (W : ℝ)) (m : ℕ) (hm : 2*m < missing H p) :
    let E := ends w H W p m
    N.Valid E.paid ∧ E.paid.card ≤ 2*m ∧ d * (m+1) ≤ 12*E.left.card ∧
      d * (m+1) ≤ 12*E.right.card ∧
      ∀ K, H ⊆ K → E.paid ⊆ K → ∀ a ∈ E.left, ∀ b ∈ E.right,
        N.Bridges H K a b (missing H p) → N.Route K s t (N.cost p + 4*(W : ℝ)) := by
  have hc := split_spec H p m (by omega)
  unfold ends
  generalize splitAt H p m = C at hc ⊢
  obtain ⟨u,l,q⟩ := C
  obtain ⟨hp,hl,f,hf,ef,wf⟩ := hc
  change p = l.append q at hp
  change missing H l = m at hl
  subst p
  rw [missing_append] at hm
  dsimp only
  have hx := split_spec H q.reverse m (by rw [missing_reverse]; omega)
  generalize splitAt H q.reverse m = D at hx ⊢
  obtain ⟨v,r,g⟩ := D
  obtain ⟨hq,hr,z,hz,ez,wz⟩ := hx
  change q.reverse = r.append g at hq
  change missing H r = m at hr
  have hsp := Short.left l q hs
  have hsq := Short.right l q hs
  have hsr := Short.left r g (hq ▸ hsq.reverse : N.Short (r.append g))
  have wq (e : Sym2 V) (he : e ∈ q.reverse.edges) : N.w e ≤ (W : ℝ) := by
    apply hW
    simp only [Walk.edges_append,List.mem_append]
    exact Or.inr (by simpa using he)
  obtain ⟨A,hA,ha⟩ := endSet L l hsp (fun e he => hW e (by simp [he])) ⟨f,hf,ef,hW _ wf⟩
  obtain ⟨B,hB,hb⟩ := endSet L r hsr
    (fun e he => wq e (by rw [hq]; simp [he])) ⟨z,hz,ez,wq _ wz⟩
  rw [hl] at hA
  rw [hr] at hB
  refine ⟨(buy_valid l).union (buy_valid r.reverse),?_,?_,?_,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (buy_card l) (buy_card r.reverse)).trans
    rw [hl,missing_reverse,hr]
    omega
  · exact hA.trans (Nat.mul_le_mul_left _ (card_le_card fun a h =>
      (near_spec hw W l a).mpr (ha a h)))
  · exact hB.trans (Nat.mul_le_mul_left _ (card_le_card fun b h =>
      (near_spec hw W r b).mpr (hb b h)))
  intro K inc hF a h1 b h2 hbr
  have eq : q = g.reverse.append r.reverse := by
    simpa using congrArg Walk.reverse hq
  rw [eq] at hbr ⊢
  exact detour l g.reverse r.reverse
    (buy_uses _ inc (subset_union_left.trans hF))
    (buy_uses _ inc (subset_union_right.trans hF)) inc
    ((near_spec hw W l a).mp h1) ((near_spec hw W r b).mp h2).reverse le_rfl hbr

end LocalError.Pairwise
