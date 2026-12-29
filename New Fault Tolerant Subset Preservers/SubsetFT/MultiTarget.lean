import SubsetFT.Many
namespace SubsetFT.Multi
open Directed Rect Sharp
variable {n : Nat}

theorem theorem7 (G : Rel n) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ D : Edges n, D.length^6 ≤ (2784*height n)^6*n^8*S.length^5 ∧
      Preserves G (keep G D) (unit n) (rootPairs s S) (General true) := by
  obtain ⟨D,l,h⟩ := buildMany true G s S nd
  obtain ⟨M,m,j⟩ := buildMany false G s S nd
  refine ⟨D ++ M,?_,preserves_of_route (fun _ _ e => e.1) ?_⟩
  · rw [List.length_append]
    have le : (max D.length M.length)^6 ≤ (1392*height n)^6*n^8*S.length^5 := by
      rcases Nat.le_total D.length M.length with a|b
      · rwa [Nat.max_eq_right a]
      · rwa [Nat.max_eq_left b]
    apply Nat.le_trans (Nat.pow_le_pow_left
      (show D.length+M.length ≤ 2*max D.length M.length by omega) 6)
    rw [Nat.mul_pow,show 2784*height n = 2*(1392*height n) by rw [← Nat.mul_assoc],
      Nat.mul_pow 2 (1392*height n),Nat.mul_assoc (2^6),Nat.mul_assoc (2^6)]
    exact Nat.mul_le_mul_left _ le
  · rintro f (a|b) x y xy r z
    · obtain ⟨_,q,k⟩ := (h.2 f a x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨⟨u.1.1,List.mem_append_left _ u.1.2⟩,u.2⟩),k⟩
    · obtain ⟨_,q,k⟩ := (j.2 f b x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨⟨u.1.1,List.mem_append_right _ u.1.2⟩,u.2⟩),k⟩

def acceptMany (g : Matrix n) (s : Fin n) (S : Hit.V n) (D : Edges n) :=
  decide (D.length^6 ≤ (2784*height n)^6*n^8*S.length^5) && verifyFT g (unit n) s S D

def selectMany (g : Matrix n) (s : Fin n) (S : Hit.V n) :=
  (seek (acceptMany g s S) [] (candidates g)).getD []

theorem computed7 (g : Matrix n) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    let D := selectMany g s S
    let H := rel (restrict g D)
    Covers true H D ∧ D.length^6 ≤ (2784*height n)^6*n^8*S.length^5 ∧
      Preserves (rel g) H (unit n) (rootPairs s S) (General true) := by
  have h : acceptMany g s S (selectMany g s S) = true := by
    unfold selectMany
    cases e : seek (acceptMany g s S) [] (candidates g) with
    | some D => exact found _ _ _ e
    | none =>
      obtain ⟨B,len,pr⟩ := theorem7 (rel g) s S nd
      let M := (candidates g).filter fun e => B.contains e
      have sub : M.Sublist (candidates g) := List.filter_sublist
      have l := ((candidates_nd g).sublist sub).length_le_of_subset
        (l₂ := B) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      apply False.elim
      apply exhaustive _ _ _ e sub
      rw [List.append_nil,acceptMany,Bool.and_eq_true,decide_eq_true_eq,
        List.length_reverse,verify_spec]
      have eq : keep (rel g) M.reverse = keep (rel g) B := by
        funext i j
        apply propext
        simp [keep,M,candidates,cross_mem,rel];exact fun h _ => h
      rw [eq]
      exact ⟨Nat.le_trans (Nat.pow_le_pow_left l _) len,pr⟩
  rw [acceptMany,Bool.and_eq_true,decide_eq_true_eq,verify_spec] at h
  simp only [rel_restrict]
  exact ⟨fun _ _ k => .inl k.2,h⟩
end SubsetFT.Multi
