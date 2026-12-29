import SubsetFT.Sixth
namespace SubsetFT.Multi
open Rect Directed Sharp
variable {n : Nat}

/-- Pay once per target for distant pairs in the graph avoiding that target's spine. -/
theorem seed (G : Rel n) (s : Fin n) (S : Hit.V n) {L B : Nat}
    (hL : 0 < L) (large : n ≤ L*B) :
    ∃ p Z, Z.length ≤ S.length*(2*n*B)+(n+S.length*(2*n)) ∧
      Initial G (unit n) s S p Z ∧ ∀ t, t ∈ S → Far (corridor G s t p) L Z := by
  obtain ⟨p,W,wl,start⟩ := initial (positive G) s S
  have all : ∀ t, ∃ D, D.length ≤ 2*n*B ∧ Far (corridor G s t p) L D := by
    intro t
    obtain ⟨D,l,k⟩ := longPairs (corridor G s t p) L
    refine ⟨D,?_,k⟩
    apply Nat.le_of_mul_le_mul_right _ hL
    exact Nat.le_trans l (Nat.le_trans (Nat.mul_le_mul_right (2*n) large)
      (Nat.le_of_eq (by ac_rfl)))
  obtain ⟨D,ld,ok⟩ := bundle S (fun t => Far (corridor G s t p) L) _ all
  refine ⟨p,D ++ W,by rw [List.length_append];exact Nat.add_le_add ld wl,
    ⟨start.1,fun _ _ e => List.mem_append_right _ (start.2.1 _ _ e),?_⟩,?_⟩
  · intro t ht
    obtain ⟨R,back,cr⟩ := start.2.2 t ht
    exact ⟨R,back,fun _ _ e => List.mem_append_right _ (cr _ _ e)⟩
  intro t ht u v a h lt
  obtain ⟨_,sub,k⟩ := ok t ht
  exact (k u v a h lt).mono (fun _ _ e => ⟨e.1,List.mem_append_left _ (sub e.2)⟩)

theorem buildMany (vertex : Bool) (G : Rel n) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ Z : Edges n, Z.length^6 ≤ (1392*height n)^6*n^8*S.length^5 ∧
      Preserves G (keep G Z) (unit n) (rootPairs s S) (single true vertex) := by
  by_cases h : S.length = 0
  · have := List.eq_nil_of_length_eq_zero h
    subst S
    exact ⟨[],by simp,preserves_of_route (fun _ _ e => e.1) (by simp [rootPairs])⟩
  have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl
  obtain ⟨K,B,hK,hB,lim,sq,low,upper⟩ := parameters sl (Nat.pos_of_ne_zero h)
  let L := K*B*B
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hK hB) hB
  obtain ⟨p,W,wl,start,far⟩ := seed G s S hL low
  let f := Frame.mk G s p
  obtain ⟨E,M,J,U,⟨le,be⟩,⟨lm,bm⟩,all,jobs,jobs'⟩ := classes vertex start nd far hK lim
  let F := Tasks p vertex G (unit n) s W
  obtain ⟨D,ld,shared⟩ := sharing f (L+2) E (List.range K) J F (K*B) (Nat.mul_pos hK hB) jobs
  obtain ⟨R,lr,individual⟩ := sharing f (L+2) M S U F B hB jobs'
  rw [List.length_range] at ld
  let Z := (D ++ R) ++ W
  refine ⟨Z,?_,?_⟩
  · apply sixth sq upper
    unfold Z
    rw [List.length_append,List.length_append]
    apply costs hK hB (Nat.succ_pos _) (Nat.le_of_lt lim) le lm wl
    · exact Nat.le_trans ld (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 be)) (Nat.le_refl _))
    · exact Nat.le_trans lr (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 bm)) (Nat.le_refl _))
  · apply finish vertex (positive G) start (fun _ h => List.mem_append_right _ h)
    intro x t ht
    have patch : ∃ A', A' ⊆ D ++ R ∧ F (x,t) A' := by
      rcases all x t ht with a|b
      · obtain ⟨A',sub,k⟩ := shared _ a
        exact ⟨A',fun _ h => List.mem_append_left _ (sub h),k⟩
      · obtain ⟨A',sub,k⟩ := individual _ b
        exact ⟨A',fun _ h => List.mem_append_right _ (sub h),k⟩
    obtain ⟨A',sub,k⟩ := patch
    apply Supports.more k
    intro e he
    rcases List.mem_append.mp he with a|b
    · exact List.mem_append_left _ (sub a)
    · exact List.mem_append_right _ b

theorem theorem31 (G : Rel n) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ Z : Edges n, Covers true H Z ∧
      Z.length^6 ≤ (1392*height n)^6*n^8*S.length^5 ∧
      Preserves G H (unit n) (rootPairs s S) (single true true) := by
  obtain ⟨Z,l,h⟩ := buildMany true G s S nd
  exact ⟨keep G Z,Z,fun _ _ e => .inl e.2,l,h⟩
end SubsetFT.Multi
