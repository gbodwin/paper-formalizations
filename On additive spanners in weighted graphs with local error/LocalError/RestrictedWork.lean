import LocalError.OrderedBuild
import LocalError.SweepBill

namespace LocalError.Finish
open SimpleGraph Ordered DP Finset TwoDP
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {vs : List V} {t : V}

def restricted (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Edges V) (t : V) : ℕ → Trace G t
  | 0 => layer vs (fun _ => DP.score w) (fun i => stop G i.1 t)
  | h+1 =>
    let a := restricted G vs w H t h
    let b := layer vs (fun _ => DP.score w) (fun i => options H vs a.rows i.1 i.2)
    ⟨b.rows,a.bill.plus b.bill⟩

omit [Fintype V] in
theorem restriction (vs : List V) (w : Sym2 V → ℚ) (H : Edges V) (h : ℕ) :
    (restricted G vs w H t h).rows = (DP.sweep G vs w H t 0 h).rows := by
  induction h with
  | zero => simp only [restricted,DP.sweep,rows_eq]
  | succ h ih => simp only [restricted,DP.sweep,rows_eq,ih]

variable {N : Network V} [DecidableRel N.G.Adj]

omit [Fintype V] in
theorem restricted_work (hv : ∀ v, v ∈ vs) (w : Sym2 V → ℚ) (H : Edges V) (t : V) (h : ℕ) :
    Bill.ok h (h*(vs.length*vs.length)) (restricted N.G vs w H t h).bill := by
  let rank := (fun _ => DP.score w : (v : V) → N.G.Walk v t → _)
  induction h with
  | zero =>
    simpa only [Nat.zero_mul,Nat.mul_zero,restricted] using
        layer_ok vs rank (fun i => stop N.G i.1 t) 0 0 (fun i _ => stop_count N.G i.1 t)
          (fun _ _ _ hm => (stop_short hm).le)
  | succ h ih =>
    let T := restricted N.G vs w H t h
    let L := fun i : V × ℕ => options H vs T.rows i.1 i.2
    have hl (i) (_ : i ∈ states vs 0) : (L i).length ≤ vs.length+1 := by
      unfold L options
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add (List.length_filterMap_le _ _) (stop_count ..)
    have hw (i) (hi : i ∈ states vs 0) (p) (hp : p ∈ L i) : p.length ≤ h+1 := by
      obtain ⟨s,b⟩ := i
      have he : b = 0 := by simpa using (List.mem_product.mp hi).2
      subst b
      rcases List.mem_append.mp hp with ha|ha
      · simp [stop_short ha]
      obtain ⟨v,_,he⟩ := List.mem_filterMap.mp ha
      unfold extend at he
      split at he
      · split at he
        · obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
          have he : fetch (v,0) T.rows = some q := by
            have ec : (fun b => fetch (v,b) T.rows) (0 - toll H s v) = some q := hq
            rw [Nat.zero_sub] at ec
            exact ec
          unfold T at he
          rw [restriction] at he
          have best : DP.Best H w h 0 (fetch (v,0) (DP.sweep N.G vs w H t 0 h).rows) :=
            DP.sweep_best hv le_rfl
          simpa using (best.1 q he).1
        · contradiction
      · contradiction
    have ha : Bill.ok (h+1) (h*(vs.length*vs.length)) T.bill :=
      ⟨ih.1,ih.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ h)))⟩
    rw [Nat.succ_mul]
    exact Bill.merge ha (layer_ok vs rank L _ _ hl hw)

end LocalError.Finish
