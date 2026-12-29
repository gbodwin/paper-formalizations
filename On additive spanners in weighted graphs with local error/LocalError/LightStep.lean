import LocalError.MassCharge

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {H K T : Finset (Sym2 V)}
    {C β g α : ℝ} {L : ℕ}

theorem lightStep (ht : N.Connected T) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hb0 : 0 ≤ β) (hb : β ≤ 1) (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α)) (z : V × V) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ H, T ⊆ H → N.Valid H → N.Rich H (N.mass T g) (N.weight T) C β →
      ¬N.Good H z (4*β+4*α) →
      ∃ K, H ⊆ K ∧ N.Valid K ∧ N.Good K z (4*β+4*α) ∧
        α*C*N.weight K + 3*N.volume H (N.mass T g) L (2*α) W ≤
        α*C*N.weight H + 3*N.volume K (N.mass T g) L (2*α) W := by
  obtain ⟨w,_⟩ := ht z.1 z.2
  obtain ⟨p,hp,hmin⟩ := best w
  obtain ⟨hw,hwe⟩ := peak_bound p
  have hW := (peak_le p).trans (ht.bound p hp)
  refine ⟨N.peak p,hw,?_⟩
  intro H inc hv rich fail
  have good {J : Finset (Sym2 V)} (h : N.Route J z.1 z.2 (N.cost p + (4*β+4*α)*N.peak p)) :
      N.Good J z (4*β+4*α) := fun r hr => h.weaken (add_le_add (hp r)
        (mul_le_mul_of_nonneg_left (hmin r hr) (by positivity)))
  have err : N.cost p ≤ N.cost p + (4*β+4*α)*N.peak p :=
    le_add_of_nonneg_right (by positivity)
  have hm : 0 < missing H p := Nat.pos_of_ne_zero
    (fun h => fail (good ⟨p,missing_zero p h,err⟩))
  obtain ⟨i,j,l,q,r,eq,hl,hr,⟨u,au,eu,hu⟩,⟨v,av,ev,hv'⟩⟩ := trim p hm
  obtain ⟨A,hA,hf⟩ := rich i u au eu _ (hwe _ hu) hW
  obtain ⟨B,hB,hb'⟩ := rich j v av ev _ (hwe _ hv') hW
  let J := H ∪ q.edges.toFinset
  have sub : H ⊆ J := subset_union_left
  have hq : Uses J q := fun _ e => mem_union_right _ (List.mem_toFinset.mpr e)
  have hcost : N.weight J ≤ N.weight H + N.cost q :=
    (N.weight_union _ _).trans (add_le_add le_rfl (N.list_weight _).1)
  refine ⟨J,sub,hv.union (fun _ he => q.edges_subset_edgeSet (List.mem_toFinset.mp he)),
    good ⟨p,?_,err⟩,?_⟩
  · rw [eq,uses_append,uses_append]
    exact ⟨hl.mono sub,hq,hr.mono sub⟩
  have bad : ¬N.Route H z.1 z.2 (N.cost p + (4*β+4*α)*N.peak p) := fun h => fail (good h)
  have ch := massCharge ht inc hg hC hb ha ha' hL l q r (eq ▸ hp) hl hq hr sub
    (fun e he => hwe e (by rw [eq]; simp [he])) hw hW A B hA hB hf hb' (by
      rw [← eq]
      exact bad)
  linarith [mul_le_mul_of_nonneg_left hcost (mul_nonneg ha hC)]

end LocalError.Network
