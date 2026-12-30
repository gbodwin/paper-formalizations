import OnlineReachabilityPreservers.KnownBudget

/-! The growth rules need not have approximately decreasing marginal cost. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset

private theorem reach_down {n : ℕ} {G : Arcs (Fin n)}
    (down : ∀ ⦃u v⦄, Edge G u v → v.val < u.val)
    {u v} (h : Reach G u v) : v.val ≤ u.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (down e).le.trans ih

/-- Even an old set consisting of a single earlier purchase can make a
one-edge reply cost k fresh edges. -/
theorem forward_marginals (k : ℕ) :
    ∃ (G H : Arcs (Fin (k+2))) (s u t : Fin (k+2)),
    IsDAG G ∧ H ⊆ G ∧ H = forwardEdges G ∅ (s,u) ∧
    (forwardEdges G ∅ (s,t)).card = 1 ∧ (forwardEdges G H (s,t) \ H).card = k := by

  let s : Fin (k+2) := ⟨k+1,by omega⟩
  let u : Fin (k+2) := ⟨k,by omega⟩
  let t : Fin (k+2) := 0
  let H : Arcs (Fin (k+2)) := {(s,u)}
  let G : Arcs (Fin (k+2)) := univ.filter fun e => e.1.val = e.2.val + 1 ∨ e = (s,t)
  have step (x y : Fin (k+2)) : Edge G x y ↔ x.val = y.val+1 ∨ x = s ∧ y = t := by
    simp [Edge,G]
  have down : ∀ ⦃x y⦄, Edge G x y → y.val < x.val := by
    intro x y xy
    rcases (step x y).mp xy with eq | ⟨rfl,rfl⟩
    · omega
    · exact Nat.zero_lt_succ _
  have dag : IsDAG G := fun _ _ e back => (down e).not_ge (reach_down down back)
  have sub : H ⊆ G := singleton_subset_iff.mpr ((step s u).mpr (Or.inl rfl))
  have chain (f : ℕ) (x : Fin (k+2)) (small : x.val ≤ k) (fuel : x.val ≤ f) :
      x ∈ reaches G t ∧ ∃ p, growFrom G H (reaches G t) t f x = some p ∧
        p.toFinset.card = x.val ∧ ∀ e ∈ p, e.1.val ≤ x.val := by
    induction f generalizing x with
    | zero =>
      have eq : x = t := Fin.ext (Nat.eq_zero_of_le_zero fuel)
      subst x
      exact ⟨mem_reaches.mpr .refl,[],by simp [growFrom],rfl,by simp⟩
    | succ f ih =>
      by_cases last : x = t
      · subst x
        exact ⟨mem_reaches.mpr .refl,[],by simp [growFrom],rfl,by simp⟩
      have pos : 0 < x.val := Nat.pos_of_ne_zero (fun eq => last (Fin.ext eq))
      let y : Fin (k+2) := ⟨x.val-1,by omega⟩
      have less : x.val = y.val+1 := by dsimp [y]; omega
      obtain ⟨reach,p,run,count,low⟩ := ih y (by omega) (by omega)
      have edge : Edge G x y := (step x y).mpr (Or.inl less)
      obtain ⟨v,next⟩ := nextVertex_some (H := H) edge reach
      have xv := (nextVertex_spec sub next).1
      have eq : v = y := by
        rcases (step x v).mp xv with h | ⟨h,_⟩
        · exact Fin.ext (by omega)
        · rw [h] at small
          exact False.elim ((Nat.not_succ_le_self k) small)
      subst v
      refine ⟨mem_reaches.mpr ((mem_reaches.mp reach).head edge),(x,y)::p,
        by simp [growFrom,last,next,run],?_,?_⟩
      · have fresh : (x,y) ∉ p.toFinset := by
          intro mem
          have h : x.val ≤ y.val := low (x,y) (List.mem_toFinset.mp mem)
          omega
        rw [List.toFinset_cons,card_insert_of_notMem fresh,count,less]
      · intro e he
        rcases List.mem_cons.mp he with rfl|inside
        · exact le_rfl
        exact (low e inside).trans (by omega)
  obtain ⟨reach,p,run,count,low⟩ := chain (k+1) u le_rfl (Nat.le_succ _)
  have direct (v : Fin (k+2)) (edge : Edge G s v)
      (lowest : ∀ y ∈ reaches G v, Edge G s y → v ≤ y) : forwardEdges G ∅ (s,v) = {(s,v)} := by
    have sv : s ≠ v := fun eq => (down edge).ne (congrArg Fin.val eq.symm)
    have next : nextVertex G ∅ (reaches G v) s = some v := by
      have mem : v ∈ (reaches G v).filter (Edge G s) := mem_filter.mpr ⟨mem_reaches.mpr .refl,edge⟩
      obtain ⟨y,ls⟩ := least?_some (s := (reaches G v).filter (Edge G s)) ⟨v,mem⟩
      obtain ⟨ry,ey⟩ := mem_filter.mp (least?_mem ls)
      have eq := le_antisymm (least?_le ls mem) (lowest y ry ey)
      subst y
      have none : least? ((reaches G v).filter (Edge ∅ s)) = none := by
        rw [least?_eq_none]; simp [Edge]
      simp [nextVertex,none,ls]
    simp [forwardEdges,forwardPath,growFrom,sv,next]
  refine ⟨G,H,s,u,t,dag,sub,(direct u ((step s u).mpr (.inl rfl))
    (fun _ r _ => reach_down down (mem_reaches.mp r))).symm,?_,?_⟩
  · rw [direct t ((step s t).mpr (.inr ⟨rfl,rfl⟩)) (fun _ _ _ => Nat.zero_le _),card_singleton]
  have next : nextVertex G H (reaches G t) s = some u := by
    obtain ⟨v,next⟩ := nextVertex_some (H := H) ((step s u).mpr (.inl rfl)) reach
    have old : Edge H s v := by
      by_contra miss
      exact (nextVertex_spec sub next).2.2 miss u reach (mem_singleton_self _)
    have eq : v = u := by simpa [Edge,H] using old
    exact eq ▸ next
  have st : s ≠ t := by simp [s,t]
  have clean : (s,u) ∉ p.toFinset := by
    intro mem
    exact Nat.not_succ_le_self k (low (s,u) (List.mem_toFinset.mp mem))
  have path : forwardPath G H s t = some ((s,u)::p) := by
    rw [forwardPath,Fintype.card_fin,growFrom,ite_eq_right st,next]
    simp [run]
  have diff : forwardEdges G H (s,t) \ H = p.toFinset := by
    change ((forwardPath G H s t).getD []).toFinset \ H = _
    rw [path]
    ext e
    by_cases eq : e = (s,u)
    · simp [eq,H,clean]
    simp [eq,H]
  rw [diff]
  exact count

private theorem backward_cost {V : Type} [LinearOrder V] [Fintype V]
    (G H : Arcs V) (s t : V) :
    pathArcs (backwardPath (reverseArcs G) (reverseArcs H) t s) =
      reverseArcs (forwardEdges G H (s,t)) := by
  simp only [backwardPath,reverseArcs_reverseArcs,forwardEdges,pathArcs]
  cases forwardPath G H s t with
  | none => simp [reverseArcs]
  | some p =>
    ext e
    simp [reverseArcs]

theorem backward_marginals (k : ℕ) :
    ∃ (G H : Arcs (Fin (k+2))) (s u t : Fin (k+2)),
    IsDAG G ∧ H ⊆ G ∧ H = pathArcs (backwardPath G ∅ u t) ∧
    (pathArcs (backwardPath G ∅ s t)).card = 1 ∧
      (pathArcs (backwardPath G H s t) \ H).card = k := by
  obtain ⟨G,H,s,u,t,dag,sub,paid,one,many⟩ := forward_marginals k
  have empty : reverseArcs (∅ : Arcs (Fin (k+2))) = ∅ := image_empty _
  refine ⟨reverseArcs G,reverseArcs H,t,u,s,reverseArcs_dag dag,reverseArcs_mono sub,?_,?_,?_⟩
  · rw [paid,← backward_cost,empty]
  · have id := backward_cost G ∅ s t
    rw [empty] at id
    rw [id,reverseArcs_card,one]
  · have diff : reverseArcs (forwardEdges G H (s,t)) \ reverseArcs H =
        reverseArcs (forwardEdges G H (s,t) \ H) := by
      ext ⟨x,y⟩
      simp [reverseArcs,Prod.swap_eq_iff_eq_swap]
    rw [backward_cost,diff,reverseArcs_card,many]

end OnlineReachabilityPreservers.SectionFour
