import Additive.ExactGap
namespace AdditiveLB.Exact
open SimpleGraph Base
variable {V P : Type} {k : ℕ} (B : Base V P k) (r : P × P) (T : Set (P × P))

/-- The paper's T indexes disabled demands. No extra turns are removed. -/
def removed : Set (Sym2 (Node V P k)) := {e | ∃ q ∈ T, e ∈ turns B q}

def paper := (graph B Set.univ).deleteEdges (removed B T)

theorem claim_seven (hk : 0 < k) (off : r ∈ T) :
    ↑(cost k+(2*k-1)) ≤ (paper B T).edist (src B r hk) (tgt B r hk) := by
  by_contra! h
  obtain ⟨e,he,u⟩ := claim_five B r hk _ (deleteEdges_le _) h
  rw [edgeSet_deleteEdges] at he
  exact he.2 ⟨r,off,u⟩

theorem short_walk (hk : 0 < k)
    (p : (graph B Set.univ).Walk (src B r hk) (tgt B r hk))
    (h : p.length < cost k+(2*k-1)) : ∃ e ∈ p.edges, e ∈ turns B r := by
  by_contra! no
  have keep : ∀ e ∈ p.edges, e ∈ (paper B {r}).edgeSet := by
    intro e he
    rw [paper,edgeSet_deleteEdges]
    refine ⟨p.edges_subset_edgeSet he,?_⟩
    rintro ⟨q,hq,t⟩
    change q = r at hq
    exact no e he (hq ▸ t)
  have t := (claim_seven B r {r} hk rfl).trans ((p.transfer _ keep).edist_le)
  rw [Walk.length_transfer,ENat.natCast_le_natCast] at t
  exact h.not_ge t

theorem cross (M : Set (P × P)) (a b : Arc V P k)
    (h : (graph B M).Adj (right a) (left b)) : tag a b ∈ M := by
  have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
  have f {x y} (l : Link B M x y)
      (e : x = right a ∧ y = left b ∨ y = right a ∧ x = left b) : tag a b ∈ M := by
    cases l with
    | step x y _ t =>
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [right,left,radius] at t
      omega
    | start u v _ =>
      rcases e with ⟨x,_⟩|⟨x,_⟩ <;> exact absurd x.symm (apart _ _)
    | finish u v _ =>
      rcases e with ⟨_,x⟩|⟨_,x⟩ <;> exact absurd x (apart _ _)
    | turn u v _ on =>
      rcases e with ⟨x,y⟩|⟨x,_⟩
      · have i : u = a := congrArg Prod.fst x
        have j : v = b := congrArg Prod.fst y
        rwa [← i,← j]
      · exact absurd x.symm (apart _ _)
  rcases h.2 with t|t
  · exact f t (.inl ⟨rfl,rfl⟩)
  · exact f t (.inr ⟨rfl,rfl⟩)

theorem sandwich : graph B Tᶜ ≤ paper B T := by
  have lift {x y} (l : Link B Tᶜ x y) : Link B Set.univ x y := by
    cases l with
    | step _ _ h t => exact .step _ _ h t
    | start _ _ h => exact .start _ _ h
    | finish _ _ h => exact .finish _ _ h
    | turn u v h _ => exact .turn u v h (Set.mem_univ _)
  intro x y h
  apply deleteEdges_adj.mpr
  refine ⟨⟨h.1,h.2.imp lift lift⟩,?_⟩
  rintro ⟨q,hq,t⟩
  obtain ⟨a,b,i,u,v,e⟩ := id t
  have e' : (graph B Tᶜ).Adj (right a) (left b) :=
    (graph B Tᶜ).mem_edgeSet.mp (e ▸ (graph B Tᶜ).mem_edgeSet.mpr h)
  apply cross B Tᶜ a b e'
  rwa [tag_of_turn B q a b (e ▸ t)]

theorem claim_six (hk : 0 < k) (on : r ∉ T) :
    (paper B T).edist (src B r hk) (tgt B r hk) = ↑(cost k) := by
  refine le_antisymm ((edist_anti (sandwich B T)).trans (cheap B r Tᶜ hk on)) ?_
  exact lower B r 1 hk (by decide) _ (deleteEdges_le _) (.inl rfl)

end AdditiveLB.Exact
