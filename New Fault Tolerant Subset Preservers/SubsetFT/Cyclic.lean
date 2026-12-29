import SubsetFT.Balance
namespace SubsetFT.Directed
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {n : Nat}
variable {G : Rel n} {w : Cost n A}

/-- Separate fault models.
For arbitrary directed graphs, one root and an arbitrary set of targets.
Even zero-cost cycles are allowed. -/
theorem separate (dV : Bool) (nn : Nonnegative G w) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧
      D.length^4 ≤ 91^4*n^6*S.length^3 ∧
      Preserves G H w (rootPairs s S) (single true dV) := by
  by_cases h : S.length = 0
  · have := List.eq_nil_of_length_eq_zero h
    subst S
    exact ⟨fun _ _ => False,[],fun _ _ e => e.elim,by simp,
      preserves_of_route (fun _ _ e => e.elim) (by simp [rootPairs])⟩
  have sl := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl
  obtain ⟨K,B,hK,hB,lim,sq,low,upper⟩ := threshold sl (Nat.pos_of_ne_zero h)
  have pos : Positive G (refineCost w) :=
    fun _ _ e k => Nat.not_succ_le_zero 0 (k.2 (nn e))
  obtain ⟨p,L,ll,start⟩ := initial pos s S
  obtain ⟨E,M,J,U,le,lm,all,⟨posJ,jobs⟩,posU,jobs'⟩ := partition dV pos start nd hK lim
  obtain ⟨D,ld,shared⟩ := batch E (List.range K) J (Tasks p dV G (refineCost w) s L)
    (K*B) (Nat.mul_pos hK hB) posJ jobs
  obtain ⟨R,lr,individual⟩ := batch M S U (Tasks p dV G (refineCost w) s L) B hB posU jobs'
  rw [List.length_range] at ld
  let Z := (D ++ R) ++ L
  refine ⟨keep G Z,Z,fun _ _ e => .inl e.2,?_,?_⟩
  · apply fourth upper sq
    unfold Z
    rw [List.length_append,List.length_append]
    exact price hK hB low (Nat.le_trans le (Nat.mul_le_mul_left n (Nat.le_of_lt lim)))
      lm (Nat.le_of_lt lim) ll ld lr
  · apply Preserves.drop
    apply finish dV pos start (fun _ h => List.mem_append_right _ h)
    intro x t ht
    have patch : ∃ A', A' ⊆ D ++ R ∧ Tasks p dV G (refineCost w) s L (x,t) A' := by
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

theorem theorem26 (nn : Nonnegative G w) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧
      D.length^4 ≤ 91^4*n^6*S.length^3 ∧
      Preserves G H w (rootPairs s S) (single true true) :=
  separate true nn s S nd

/-- Theorem 10 with both fault models in the same subgraph. -/
theorem theorem10 (nn : Nonnegative G w) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧
      D.length^4 ≤ 182^4*n^6*S.length^3 ∧
      Preserves G H w (rootPairs s S) (General true) := by
  obtain ⟨H,D,c,d,h⟩ := theorem26 nn s S nd
  obtain ⟨J,M,e,m,j⟩ := separate false nn s S nd
  let U : Rel n := fun x y => H x y ∨ J x y
  refine ⟨U,D ++ M,?_,?_,preserves_of_route (fun _ _ z =>
    z.elim (fun k => h.1 k) (fun k => j.1 k)) ?_⟩
  · rintro x y (a|b)
    · exact .inl (List.mem_append_left _ ((c a).resolve_right (by simp)))
    · exact .inl (List.mem_append_right _ ((e b).resolve_right (by simp)))
  · rw [List.length_append]
    have le : (max D.length M.length)^4 ≤ 91^4*n^6*S.length^3 := by
      rcases Nat.le_total D.length M.length with a|b
      · rwa [Nat.max_eq_right a]
      · rwa [Nat.max_eq_left b]
    apply Nat.le_trans (Nat.pow_le_pow_left
      (show D.length+M.length ≤ 2*max D.length M.length by omega) 4)
    rw [Nat.mul_pow,show (182:Nat) = 2*91 by decide,Nat.mul_pow 2 91,
      Nat.mul_assoc (2^4),Nat.mul_assoc (2^4)]
    exact Nat.mul_le_mul_left _ le
  · rintro f (a|b) x y xy r z
    · obtain ⟨_,q,k⟩ := (h.2 f a x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨.inl u.1,u.2⟩),k⟩
    · obtain ⟨_,q,k⟩ := (j.2 f b x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨.inr u.1,u.2⟩),k⟩
end SubsetFT.Directed
