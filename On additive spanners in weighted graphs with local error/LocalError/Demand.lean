import LocalError.Neighbors

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {N : Network V} {s t : V}
  {H K : Finset (Sym2 V)} {d : ℕ}

/-- Minimize the local benchmark among all shortest paths. This allows
the resulting spanner to work for every consistent tie-breaking at once. -/
theorem best (p : N.G.Walk s t) :
    ∃ q : N.G.Walk s t, N.Short q ∧ ∀ r : N.G.Walk s t, N.Short r → N.peak q ≤ N.peak r := by
  classical
  let S : Finset ℝ := insert 0 (univ.image N.w)
  have hS (a : Finset (Sym2 V)) : a.fold max 0 N.w ∈ S := by
    induction a using Finset.induction_on with
    | empty => simp [S]
    | @insert e a he ih =>
      rw [fold_insert he]
      rcases le_total (N.w e) (a.fold max 0 N.w) with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  let T := S.filter (fun u => ∃ q : N.G.Walk s t, N.Short q ∧ N.peak q = u)
  have mem (q : N.G.Walk s t) (h : N.Short q) : N.peak q ∈ T :=
    mem_filter.mpr ⟨hS _,q,h,rfl⟩
  obtain ⟨q,hq⟩ := short_exists p
  obtain ⟨u,hu,hm⟩ := exists_min_image T id ⟨_,mem q hq⟩
  obtain ⟨r,hr,rfl⟩ := (mem_filter.mp hu).2
  exact ⟨r,hr,fun a ha => hm _ (mem a ha)⟩

def Good (N : Network V) (H : Finset (Sym2 V)) (z : V × V) (c : ℝ) : Prop :=
  ∀ p : N.G.Walk z.1 z.2, N.Short p → N.Route H z.1 z.2 (N.cost p + c * N.peak p)

omit [Fintype V] in
theorem Good.mono {z : V × V} {c : ℝ} (h : N.Good H z c) (hsub : H ⊆ K) :
    N.Good K z c := fun p hp => (h p hp).mono hsub

/-- Either buy the missing edges or hit the neighborhood with one tree. -/
theorem demand (L : N.Light d H) (z : V × V) :
    ∃ (A : Finset V) (F : Finset (Sym2 V)), N.Valid F ∧ d * F.card ≤ 6 * A.card ∧
      N.Good (H ∪ F) z 2 ∧ ∀ v ∈ A, ∀ B, N.Rooted B v → N.Good B z 2 := by
  by_cases h : Nonempty (N.G.Walk z.1 z.2)
  · obtain ⟨p,hp,hbest⟩ := best h.some
    obtain ⟨A,hA,hn⟩ := lemma1 L p hp (peak_bound p).2
    let F := (p.edges.filter (fun e => decide (e ∉ H))).toFinset
    have hF : F.card ≤ missing H p := List.toFinset_card_le _
    have hb (r : N.G.Walk z.1 z.2) (hr : N.Short r) :
        N.cost p + 2*N.peak p ≤ N.cost r + 2*N.peak r :=
      add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by norm_num))
    refine ⟨A,F,?_,(Nat.mul_le_mul_left d hF).trans hA,?_,?_⟩
    · intro e he
      exact p.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1
    · intro r hr
      refine ⟨p,?_,(le_add_of_nonneg_right (mul_nonneg (by norm_num) (peak_bound p).1)).trans
        (hb r hr)⟩
      intro e he
      by_cases hh : e ∈ H
      · exact mem_union_left _ hh
      exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he,decide_eq_true hh⟩))
    · exact fun v hv B hB r hr => ((hn v hv).hit hB).weaken (hb r hr)
  exact ⟨∅,∅,by simp [Valid],by simp,fun r => (h ⟨r⟩).elim,by simp⟩

end LocalError.Network
