import Better.Separation
namespace Better.Balls.Strip
open Finset
variable {l w r : ℕ} {p : Bool}

def spine (l : ℕ) (d : Fin w) : SimpleGraph (Node l w) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2 = d ∨ y.2 = d)) ∨
    ((x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val) ∧ x.2 = d ∧ y.2 = d)
  symm := ⟨by
    rintro x y (⟨h,k,s⟩|⟨h,a,b⟩)
    · exact .inl ⟨h.symm,Ne.symm k,s.symm⟩
    exact .inr ⟨h.symm,b,a⟩⟩
  loopless := ⟨by rintro x (⟨_,h,_⟩|⟨h,_⟩); exact h rfl; omega⟩

theorem sparse (l : ℕ) (d : Fin w) :
    (spine l d).edgeSet.ncard ≤ 2*Fintype.card (Node l w) := by
  let f := fun x : Node l w => s(x,(x.1,d))
  let g := fun x : Node l w => s(x,(Layers.layer l (x.1.val+1),d))
  have cov : (spine l d).edgeSet ⊆ f '' Set.univ ∪ g '' Set.univ := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      rcases (spine l d).mem_edgeSet.mp h with ⟨same,_,a|a⟩|⟨step|step,a,b⟩
      · have eq : (y.1,d) = x := Prod.ext same.symm a.symm
        exact .inl ⟨y,Set.mem_univ _,by unfold f; rw [eq,Sym2.eq_swap]⟩
      · have eq : (x.1,d) = y := Prod.ext same a.symm
        exact .inl ⟨x,Set.mem_univ _,by unfold f; rw [eq]⟩
      · have eq : (Layers.layer l (x.1.val+1),d) = y :=
          Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) b.symm
        exact .inr ⟨x,Set.mem_univ _,by unfold g; rw [eq]⟩
      · have eq : (Layers.layer l (y.1.val+1),d) = x :=
          Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) a.symm
        exact .inr ⟨y,Set.mem_univ _,by unfold g; rw [eq,Sym2.eq_swap]⟩
  simpa [two_mul] using (Set.ncard_le_ncard cov).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le))

theorem along (d : Fin w) (x y : Fin (l+1)) (lt : x.val < y.val) :
    (spine l d).edist (x,d) (y,d) ≤ ↑(y.val-x.val) := by
  let t : Walk (arcs (spine l d)) (x,d) (y,d) (y.val-x.val) :=
    ⟨fun i => (Layers.layer l (x.val+i),d),
      Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) rfl,
      Prod.ext (Fin.ext (by simp only [Layers.layer]; omega)) rfl,
      fun i hi => mem_arcs.mpr (.inr ⟨.inl (by simp only [Layers.layer]; omega),rfl,rfl⟩)⟩
  exact walk_bound (fun _ _ e => mem_arcs.mp e) t

/-- A common sparse additive-two subgraph for the two families. -/
theorem easy (p : Bool) (l : ℕ) (d : Fin w) : Spans (net p l w) (spine l d) 2 := by
  constructor
  · intro x y h
    rcases h with ⟨e,a,_⟩|⟨e,a,b⟩
    · exact .inl ⟨e,a⟩
    exact .inr ⟨e,.inr (a.trans b.symm)⟩
  intro x y
  obtain ⟨t,ht⟩ := (connected p l w (Nat.zero_le _ |>.trans_lt d.isLt) x y).exists_walk_length_eq_edist
  obtain ⟨a,b,_⟩ := movement ht.ge
  have star (z : Node l w) : (spine l d).edist z (z.1,d) ≤ ↑(1:ℕ) := by
    rw [Nat.cast_one,SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases eq : z.2 = d
    · exact .inr (Prod.ext rfl eq)
    exact .inl (.inl ⟨rfl,eq,.inr rfl⟩)
  have mid : (spine l d).edist (x.1,d) (y.1,d) ≤ t.length := by
    rcases lt_trichotomy x.1.val y.1.val with low|same|high
    · exact (along d _ _ low).trans (ENat.natCast_le_natCast.mpr (by omega))
    · rw [Fin.ext same]; simp
    rw [SimpleGraph.edist_comm]
    exact (along d _ _ high).trans (ENat.natCast_le_natCast.mpr (by omega))
  have back := star y
  rw [SimpleGraph.edist_comm] at back
  rw [← ht,← Nat.cast_add]
  exact combine (combine (star x) mid le_rfl) back (by omega)

theorem no_purchases {a b D E K F Q₀ Z : ℕ} {H : SimpleGraph (Node l w)}
    {I : Initial (net p l w) H a b D E K F Q₀ Z} {W : OrderPlan I} {P : Ledger (Node l w)}
    (run : Generated I W P) (d : Fin w) (inc : spine l d ≤ H) (budget : 2 ≤ allowance b D F) :
    P = fun _ => ∅ := by
  cases run with
  | empty => rfl
  | @buy B x y n _ t _ _ _ _ fail =>
    apply False.elim
    apply fail
    apply Price.real
    have q := (SimpleGraph.edist_anti inc (u := x) (v := y)).trans ((easy p l d).2 x y)
    rw [t.dist,← Nat.cast_add] at q
    exact q.trans (ENat.natCast_le_natCast.mpr (by omega))
end Better.Balls.Strip
