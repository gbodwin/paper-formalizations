import LocalError.EndPurchase
namespace LocalError.Pairwise
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}
  {vs : List V} {H : Finset (Sym2 V)} {w : Sym2 V → ℚ} {d : ℕ}

def classify (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (m k : ℕ) (z : V × V) : Plan V :=
  match route G vs w z.1 z.2 with
  | none => ⟨∅,∅,∅,∅⟩
  | some p =>
    let u := (p.edges.filter (fun e => decide (e ∉ H))).length
    if u ≤ 2*m then ⟨pay H p,∅,∅,∅⟩
    else if k < u then ⟨∅,around w H p,∅,∅⟩
    else ends w H (Ordered.top w p) p m

def Prepared (N : Network V) (H : Finset (Sym2 V)) (d m k : ℕ)
    (z : V × V) (E : Plan V) : Prop :=
  N.Valid E.paid ∧ E.paid.card ≤ 2*m ∧
    ∀ K, H ⊆ K → E.paid ⊆ K → ¬N.Good K z 4 →
      (d * (k+1) ≤ 6*E.large.card ∧ ∀ v ∈ E.large, ¬N.Rooted K v) ∨
      (d * (m+1) ≤ 12*E.left.card ∧ d * (m+1) ≤ 12*E.right.card ∧
        ∀ a ∈ E.left, ∀ b ∈ E.right, ¬N.Bridges H K a b k)

theorem classify_spec [DecidableRel N.G.Adj] (hv : ∀ v, v ∈ vs)
    (hw : ∀ e, (w e : ℝ) = N.w e) (L : N.Light d H) (m k : ℕ) (z : V × V) :
    Prepared N H d m k z (classify N.G vs w H m k z) := by
  unfold classify
  cases h : route N.G vs w z.1 z.2 with
  | none =>
    exact ⟨by simp [Valid],by simp,fun _ _ _ hb => (hb (fun p => (absent hv h p).elim)).elim⟩
  | some p =>
    obtain ⟨hp,hbest⟩ := route_spec hv hw h
    have hW := peak_bound p
    have good {J : Finset (Sym2 V)} (h : N.Route J z.1 z.2 (N.cost p + 4*N.peak p)) :
        N.Good J z 4 := by
      intro r hr
      exact h.weaken (add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by norm_num)))
    dsimp only
    split
    next hs =>
      refine ⟨buy_valid p,(buy_card p).trans hs,?_⟩
      intro K hK hF hb
      exact (hb (good ⟨p,buy_uses _ hK hF,le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hW.1)⟩)).elim
    next hs =>
      split
      next hl =>
        obtain ⟨A,hA,hn⟩ := attached_count L p hp hW.2
        have sub : A ⊆ around w H p := fun v hm => (around_spec hw p v).mpr (hn v hm)
        refine ⟨by simp [Valid],by simp,?_⟩
        intro K _ _ hb
        refine Or.inl ⟨(Nat.mul_le_mul_left d hl).trans (hA.trans
          (Nat.mul_le_mul_left _ (card_le_card sub))),?_⟩
        intro v hm hr
        exact hb (good ((((around_spec hw p v).mp hm).near.hit hr).weaken (by linarith [hW.1])))
      next hl =>
        obtain ⟨hF,hc,hA,hB,hb⟩ := end_spec hw L p hp (Ordered.top w p)
          (by rw [top_cast hw]; exact hW.2) m (lt_of_not_ge hs)
        rw [top_cast hw] at hb
        refine ⟨hF,hc,?_⟩
        intro K hK hf hbad
        refine Or.inr ⟨hA,hB,?_⟩
        intro a ha b ht hbr
        exact hbad (good (hb K hK hf a ha b ht (fun q hq => hbr q (hq.trans (le_of_not_gt hl)))))

end LocalError.Pairwise
