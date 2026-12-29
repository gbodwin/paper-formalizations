import SourceAudit.Ties
import LocalError.Plan

/-! L624–633. The exact n−1 bound for rooted purchases also holds
with isolated vertices. Only the reachable component requires paths. -/
namespace LocalError.Network.Ties
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}

theorem treeBound (N : Network V) (x : V) :
    ∃ H, N.Valid H ∧ H.card ≤ Fintype.card V - 1 ∧ N.Rooted H x := by
  classical
  let out (s : V) := (univ : Finset (Sym2 V)).filter fun e =>
    ∃ (t : V) (a : N.G.Adj s t) (p : N.G.Walk t x), Chosen (.cons a p) ∧ e = s(s,t)
  have size (s : V) : (out s).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨_,t,a,p,hp,rfl⟩ := mem_filter.mp he
    obtain ⟨_,u,b,q,hq,rfl⟩ := mem_filter.mp hf
    have heq := (Walk.cons.inj (unique hp hq)).1
    rw [heq]
  let B := univ.erase x
  let F := B.biUnion out
  refine ⟨F,?_,?_,?_⟩
  · intro e he
    obtain ⟨s,_,h⟩ := mem_biUnion.mp he
    obtain ⟨_,t,a,_,_,rfl⟩ := mem_filter.mp h
    exact N.G.mem_edgeSet.mpr a
  · have hb : B.card = Fintype.card V - 1 := by simp [B]
    simpa only [mul_one,hb] using card_biUnion_le_card_mul B out 1 (fun v _ => size v)
  have used (s y : V) (p : N.G.Walk s y) (h : Chosen p) (ht : x = y) : Uses F p := by
    induction p with
    | nil => simp [Uses]
    | @cons s t u a p ih =>
      have ne : s ≠ u := by
        rintro rfl
        have hh := h.1 .nil
        rw [cost_nil,cost_cons] at hh
        linarith [N.pos s(s,t),cost_nonneg p]
      have hp : Chosen p := subpath (.cons a .nil) p .nil (by simpa using h)
      have hu : Uses F p := ih hp ht
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · apply mem_biUnion.mpr
        refine ⟨s,mem_erase.mpr ⟨fun eq => ne (eq.trans ht),mem_univ _⟩,?_⟩
        subst u
        exact mem_filter.mpr ⟨mem_univ _,t,a,p,h,rfl⟩
      exact hu _ he
  intro s p
  obtain ⟨q,hq,_⟩ := consistent p
  exact ⟨q,used _ _ q hq rfl,hq.1 p⟩

theorem rootsBound (N : Network V) (R : Finset V) :
    ∃ T, N.Valid T ∧ T.card ≤ R.card * (Fintype.card V - 1) ∧
      ∀ K, T ⊆ K → ∀ x ∈ R, N.Rooted K x := by
  choose B hv hn hr using treeBound N
  refine ⟨R.biUnion B,validUnion _ hv,card_biUnion_le_card_mul _ _ _ (fun v _ => hn v),?_⟩
  exact fun _ h v hv s p => (hr v s p).mono ((inUnion _ hv).trans h)

end LocalError.Network.Ties
