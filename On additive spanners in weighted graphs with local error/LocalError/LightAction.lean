import LocalError.Rescale
namespace LocalError.Lamp
open SimpleGraph Finset Network Finish Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {T H : Edges V} {C β g α : ℝ} {L : ℕ} {vs : List V} {w : Sym2 V → ℚ} {c : ℚ}

def plan (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (z : V × V) : Job V :=
  match route G vs w z.1 z.2 with
  | none => blank
  | some p => ⟨Ordered.top w p,price w p,∅,p.edges.toFinset⟩

def tasks (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) :=
  (vs.product vs).map (fun z => ((z,plan G vs w z,0) : (V × V) × Job V × ℕ))

theorem fetch_plan (G : SimpleGraph V) [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs)
    (w : Sym2 V → ℚ) (z : V × V) :
    read (tasks G vs w) z = plan G vs w z := by
  have hm : z ∈ vs.product vs := List.mem_product.mpr ⟨hv _,hv _⟩
  unfold tasks Finish.read
  split
  next h =>
    have hh := List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨z,hm,rfl⟩)
    simp at hh
  next a h =>
    have hh : a.1 = z := by simpa using List.find?_some h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    change x = z at hh
    subst x
    rfl

theorem action (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (ht : N.Connected T) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hb0 : 0 ≤ β) (hb : β ≤ 1) (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α) ∨ (β = 0 ∧ L = 4))
    (hc : (c:ℝ) = 4*β+4*α) (z : V × V) (inc : T ⊆ H) (valid : N.Valid H)
    (rich : N.Rich H (N.mass T g) (N.weight T) C β) :
    let D := read (tasks N.G vs w) z
    let J := visit N.G vs w c H z D
    0 ≤ (D.peak:ℝ) ∧ H ⊆ J ∧ N.Valid J ∧ N.Good J z (4*β+4*α) ∧
      α*C*N.weight J + 3*N.volume H (N.mass T g) L (2*α) D.peak ≤
      α*C*N.weight H + 3*N.volume J (N.mass T g) L (2*α) D.peak := by
  rw [fetch_plan _ hv]
  unfold plan
  split
  next h => exact (absent hv h (ht z.1 z.2).choose).elim
  next p h =>
    obtain ⟨hp,hmin⟩ := route_spec hv hw h
    obtain ⟨hw0,hwe⟩ := peak_bound p
    have hW := (peak_le p).trans (ht.bound p hp)
    have good {J : Edges V} (h : N.Route J z.1 z.2 (N.cost p + (4*β+4*α)*N.peak p)) :
        N.Good J z (4*β+4*α) := fun r hr => h.weaken (add_le_add (hp r)
          (mul_le_mul_of_nonneg_left (hmin r hr) (by positivity)))
    dsimp only [visit]
    rw [top_cast hw]
    refine ⟨hw0,?_⟩
    split
    next ok =>
      rw [fits_spec hv hw,Rat.cast_add,price_cast hw,Rat.cast_mul,hc,top_cast hw] at ok
      exact ⟨Subset.rfl,valid,good ok,le_rfl⟩
    next bad =>
      rw [fits_spec hv hw,Rat.cast_add,price_cast hw,Rat.cast_mul,hc,top_cast hw] at bad
      have err : N.cost p ≤ N.cost p + (4*β+4*α)*N.peak p :=
        le_add_of_nonneg_right (by positivity)
      have hm : 0 < missing H p := Nat.pos_of_ne_zero
        (fun h => bad ⟨p,missing_zero p h,err⟩)
      obtain ⟨i,j,l,q,r,eq,hl,hr,⟨u,au,eu,hu⟩,⟨v,av,ev,hv'⟩⟩ := trim p hm
      obtain ⟨A,hA,hf⟩ := rich i u au eu _ (hwe _ hu) hW
      obtain ⟨B,hB,hb'⟩ := rich j v av ev _ (hwe _ hv') hW
      let J := H ∪ q.edges.toFinset
      have sub : H ⊆ J := subset_union_left
      have hq : Uses J q := fun _ e => mem_union_right _ (List.mem_toFinset.mpr e)
      have same : H ∪ p.edges.toFinset = J := by
        ext e
        simp only [J,eq,mem_union,List.mem_toFinset,Walk.edges_append,List.mem_append]
        exact ⟨fun h => by
          rcases h with h|(h|h|h)
          · exact .inl h
          · exact .inl (hl _ h)
          · exact .inr h
          · exact .inl (hr _ h), fun h => h.imp_right fun he => Or.inr (Or.inl he)⟩
      rw [same]
      have hcost : N.weight J ≤ N.weight H + N.cost q :=
        (N.weight_union _ _).trans (add_le_add le_rfl (N.list_weight _).1)
      refine ⟨sub,valid.union (fun _ he => q.edges_subset_edgeSet (List.mem_toFinset.mp he)),
        good ⟨p,?_,err⟩,?_⟩
      · rw [eq,uses_append,uses_append]
        exact ⟨hl.mono sub,hq,hr.mono sub⟩
      have ch := sharper ht inc hg hC hb ha ha' hL l q r (eq ▸ hp) hl hq hr sub
        (fun e he => hwe e (by rw [eq]; simp [he])) hw0 hW A B hA hB hf hb' (by
          rw [← eq]
          exact bad)
      linarith [mul_le_mul_of_nonneg_left hcost (mul_nonneg ha hC)]
end LocalError.Lamp
