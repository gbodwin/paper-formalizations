import SignalSafety
import ReadTemporal

namespace IndependentTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery CheckTemporal
open RestorableShortestPaths.Distributed.Additive RestorableShortestPaths.Distributed.Sample CheckSpannerBudget
variable {n c σ m m' D k t f : Nat} {x : Fin n} {G G' : Graph (Fin n)} {P P' : Neighbors n}
    {C C' : Finset (Fin n)} {edge : Fin m → Arc (Fin n)} {edge' : Fin m' → Arc (Fin n)}

theorem keep_exact (hp : Input G P) {y : Fin n} (hy : y ∈ P x) (a : Notices n) :
    Additive.keep P C f a x y = true ↔ (assembled P C f (accepted P a)).adj x y := by
  simp only [Additive.keep,assembled,Graph.join,Bool.or_eq_true,accepted_known hp a x y,
    endpoint_rule hp ((hp x y).mp hy),or_assoc]

def Spans (P P' : Neighbors n) (x : Fin n) (C C' : Finset (Fin n)) (f : Nat)
    (a b : Notices n) (A B : Lines n) (c k : Nat) : Prop :=
  (∀ u v, (A u v).length = 2+k ∧ (B u v).length = 2+k ∧
    (∀ w, some w ∈ A u v → w.length ≤ (48+2*(c+2))*n.log2) ∧
    (∀ w, some w ∈ B u v → w.length ≤ (48+2*(c+2))*n.log2)) ∧
  (∀ t < 2+k, Before (P x) x A B t → ∀ y, (A x y)[t]? = (B x y)[t]?) ∧
  (Before (P x) x A B (2+k) → ∀ y ∈ P x, (assembled P C f (accepted P a)).adj x y ↔
    (assembled P' C' f (accepted P' b)).adj x y)

theorem span_check {a b : Notices n} {A B : Lines n}
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    (ha : ∀ u v, valid n (c+2) (2+k) (A u v)) (hb : ∀ u v, valid n (c+2) (2+k) (B u v))
    (causal : Safe (P x) x A B (∀ y ∈ P x, Additive.keep P C f a x y = Additive.keep P' C' f b x y)) :
    Spans P P' x C C' f a b A B c k := by
  refine ⟨fun u v => ⟨(ha u v).1,(hb u v).1,(ha u v).2,(hb u v).2⟩,?_,?_⟩
  · intro t _ h y
    have e := causal.send t (getPrefix h) y
    have z := congrArg (fun l : Block => l[t]?) e
    simpa only [List.getElem?_take_of_lt (Nat.lt_succ_self t)] using z
  · intro h y hy
    have done := causal.done (fun v hv => by
      simpa only [List.take_of_length_le (ha v x).1.le,List.take_of_length_le (hb v x).1.le]
        using getPrefix h v hv)
    rw [← keep_exact hp hy,← keep_exact hp' (show y ∈ P' x from same ▸ hy),done y hy]

theorem additive₂ {z : Coin n 2 × Random₂ n m c} {z' : Coin n 2 × Random₂ n m' c}
    (hn : 2 ≤ n) (h : Presentation G (List.ofFn edge)) (h' : Presentation G' (List.ofFn edge'))
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    (ht : ∀ y ∈ P x, x < y → distribute (ordered edge) z.2.1 x y = distribute (ordered edge') z'.2.1 x y)
    (hc : z.1 x = z'.1 x) (hr : z.2.2.1 x = z'.2.2.1 x)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) (D : Nat) :
    let U := centers z.1
    let V := centers z'.1
    let j := pipeline n (quota n 2 c) D 2
    Spans P P' x U V 2 (PortExecution.outputs₂ P edge (c+2) j U z.2)
      (PortExecution.outputs₂ P' edge' (c+2) j V z'.2)
      (fun u v => signals P U 2 u ++ all₂ P edge D U z.2 u v)
      (fun u v => signals P' V 2 u ++ all₂ P' edge' D V z'.2 u v)
      c (total₂ n (quota n 2 c) D (c+2)) := by
  intro U V j
  have center : x ∈ U ↔ x ∈ V := by simp [U,V,hc]
  obtain ⟨hs,hsn,_⟩ := quota_bound hn 2 c
  exact span_check hp hp' same
    (fun u v => join (signals_ok (P:=P) (f:=2) hn (c+2) U u)
        (all₂_ok hn hs hsn P edge D U z.2 u v))
    (fun u v => join (signals_ok (P:=P') (f:=2) hn (c+2) V u)
        (all₂_ok hn hs hsn P' edge' D V z'.2 u v))
    (spanner₂_safe hn hs hsn D same (owner h h' hp hp' same ht)
      center (root_owned hr) hw)
#print axioms additive₂

theorem additive₃ {z : Coin n 8 × Random₃ n m c} {z' : Coin n 8 × Random₃ n m' c}
    (hn : 2 ≤ n) (h : Presentation G (List.ofFn edge)) (h' : Presentation G' (List.ofFn edge'))
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    (ht : ∀ y ∈ P x, x < y → distribute (ordered edge) z.2.1 x y = distribute (ordered edge') z'.2.1 x y)
    (hc : z.1 x = z'.1 x) (hr : z.2.2.1 x = z'.2.2.1 x)
    (hq : z.2.2.2.1 x = z'.2.2.2.1 x)
    (hw : privateWord z.2.2.2.2 x = privateWord z'.2.2.2.2 x) (D : Nat) :
    let U := centers z.1
    let V := centers z'.1
    let j := pipeline n (quota n 8 c) D 8
    Spans P P' x U V 3 (PortExecution.outputs₃ P edge (c+2) j U z.2)
      (PortExecution.outputs₃ P' edge' (c+2) j V z'.2)
      (fun u v => signals P U 3 u ++ all₃ P edge D U z.2 u v)
      (fun u v => signals P' V 3 u ++ all₃ P' edge' D V z'.2 u v)
      c (total₃ n (quota n 8 c) D (c+2)) := by
  intro U V j
  have center : x ∈ U ↔ x ∈ V := by simp [U,V,hc]
  obtain ⟨hs,hsn,_⟩ := quota_bound hn 8 c
  exact span_check hp hp' same
    (fun u v => join (signals_ok (P:=P) (f:=3) hn (c+2) U u)
        (all₃_ok hn hs hsn P edge D U z.2 u v))
    (fun u v => join (signals_ok (P:=P') (f:=3) hn (c+2) V u)
        (all₃_ok hn hs hsn P' edge' D V z'.2 u v))
    (spanner₃_safe hn hs hsn D same (owner h h' hp hp' same ht)
      center (root_owned hr) (root_owned hq) hw)
#print axioms additive₃
end IndependentTemporal
