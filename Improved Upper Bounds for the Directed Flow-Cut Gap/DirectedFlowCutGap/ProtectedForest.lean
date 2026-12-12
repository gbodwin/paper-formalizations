import DirectedFlowCutGap.ReducedForbiddenMass

/-! One protected arc per nonroot suffices to reach every assigned
representative. Grow the reachable region along an entering arc. -/
namespace DirectedFlowCutGap.ProtectedForest
open ForbiddenReach (keep)
variable {V : Type} [DecidableEq V] {G : Digraph V}

abbrev Goes (G : Digraph V) (s t : V) := Nonempty (DirectedWalk G s t)

omit [DecidableEq V] in
theorem widen {B C : Finset (V × V)} (sub : B ⊆ C) {s t : V}
    (path : Goes (keep G B) s t) : Goes (keep G C) s t := by
  obtain ⟨w⟩ := path
  exact ForbiddenReach.replace (F:=keep G B) (H:=keep G C)
    (fun _ _ arc => ⟨.cons ⟨arc.1,sub arc.2⟩ (.refl _)⟩) w

omit [DecidableEq V] in
theorem exits {s t : V} (S : Finset V) (p : DirectedWalk G s t)
    (start : s ∈ S) (out : t ∉ S) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | refl => exact (out start).elim
  | @cons s u t arc tail ih =>
    by_cases inside : u ∈ S
    · exact ih inside out
    · exact ⟨s,start,u,inside,arc⟩

theorem grow (G : Digraph V) (B : Finset (V × V)) (r : V → V)
    (constant : ∀ s t, (keep G B).Adj s t → r s = r t)
    (paths : ∀ s, Goes (keep G B) s (r s))
    (k : ℕ) (S : Finset V) (covered : ∀ s, r s ∉ S) (size : S.card ≤ k)
    (Y : Finset (V × V)) (sub : Y ⊆ B)
    (prior : ∀ s ∉ S, Goes (keep G Y) s (r s)) :
    ∃ C ⊆ B, C.card ≤ Y.card + k ∧ ∀ s, Goes (keep G C) s (r s) := by
  induction k generalizing S Y with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨Y,sub,le_rfl,fun s => prior s (by simp [empty])⟩
  | succ k ih =>
    by_cases any : S.Nonempty
    · obtain ⟨s,hs⟩ := any
      obtain ⟨walk⟩ := paths s
      obtain ⟨u,hu,v,hv,arc⟩ := exits S walk hs (covered s)
      let next := insert (u,v) Y
      have sub' : next ⊆ B := Finset.insert_subset arc.2 sub
      have monotone : Y ⊆ next := Finset.subset_insert _ _
      have smaller : (S.erase u).card ≤ k := by rw [Finset.card_erase_of_mem hu]; omega
      have prior' (x : V) (hx : x ∉ S.erase u) : Goes (keep G next) x (r x) := by
        by_cases same : x = u
        · subst x
          rw [constant _ _ arc]
          obtain ⟨back⟩ := widen monotone (prior v hv)
          exact ⟨.cons ⟨arc.1,Finset.mem_insert_self ..⟩ back⟩
        · exact widen monotone (prior x fun mem => hx (Finset.mem_erase.mpr ⟨same,mem⟩))
      obtain ⟨C,csub,len,done⟩ := ih (S.erase u)
        (fun x h => covered x (Finset.mem_erase.mp h).2) smaller next sub' prior'
      have inc : next.card ≤ Y.card+1 := Finset.card_insert_le ..
      exact ⟨C,csub,by omega,done⟩
    · exact ⟨Y,sub,Nat.le_add_right ..,fun s => prior s fun h => any ⟨s,h⟩⟩

theorem forest [Fintype V] (G : Digraph V) (B : Finset (V × V)) (r : V → V)
    (idempotent : ∀ s, r (r s) = r s)
    (constant : ∀ s t, (keep G B).Adj s t → r s = r t)
    (paths : ∀ s, Goes (keep G B) s (r s)) :
    ∃ C ⊆ B, C.card ≤ (Finset.univ.filter fun s => s ≠ r s).card ∧
      ∀ s, Goes (keep G C) s (r s) := by
  let S := Finset.univ.filter fun s => s ≠ r s
  have covered (s : V) : r s ∉ S := by simp [S,idempotent]
  have prior (s : V) (h : s ∉ S) : Goes (keep G ∅) s (r s) := by
    have eq : s = r s := by by_contra bad; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
    rw [← eq]
    exact ⟨.refl _⟩
  simpa only [Finset.card_empty,Nat.zero_add,S] using
    grow G B r constant paths S.card S covered le_rfl ∅ (Finset.empty_subset _) prior

end DirectedFlowCutGap.ProtectedForest
