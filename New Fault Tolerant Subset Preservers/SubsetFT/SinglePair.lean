import SubsetFT.SharpBound
namespace SubsetFT.Sharp
open Directed Rect
variable {n : Nat}

/-- Corollary 30. No ordering, connectivity, or simplicity assumption. -/
theorem corollary30 (G : Rel n) (s t : Fin n) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧ D.length^3 ≤ 68^3*n^4 ∧
      Preserves G H (unit n) (onePair s t) (single true true) := by
  obtain ⟨D,k,h⟩ := build true G s t
  exact ⟨keep G D,D,fun _ _ e => .inl e.2,k,h⟩

/-- The single-target part of Theorem 7, with the full FT convention
of Definition 2. The same output works for both kinds of failure. -/
theorem theorem7_single (G : Rel n) (s t : Fin n) :
    ∃ D : Edges n, D.length^3 ≤ 136^3*n^4 ∧
      Preserves G (keep G D) (unit n) (rootPairs s [t]) (General true) := by
  obtain ⟨D,l,h⟩ := build true G s t
  obtain ⟨M,m,j⟩ := build false G s t
  have eq : rootPairs s [t] = onePair s t := by funext i k; simp [rootPairs,onePair]
  rw [eq]
  refine ⟨D ++ M,?_,preserves_of_route (fun _ _ e => e.1) ?_⟩
  · rw [List.length_append]
    have le : (max D.length M.length)^3 ≤ 68^3*n^4 := by
      rcases Nat.le_total D.length M.length with a|b
      · rwa [Nat.max_eq_right a]
      · rwa [Nat.max_eq_left b]
    apply Nat.le_trans (Nat.pow_le_pow_left
      (show D.length+M.length ≤ 2*max D.length M.length by omega) 3)
    rw [Nat.mul_pow,show (136:Nat) = 2*68 by decide,Nat.mul_pow 2 68,Nat.mul_assoc (2^3)]
    exact Nat.mul_le_mul_left _ le
  · rintro f (a|b) x y xy r z
    · obtain ⟨_,q,k⟩ := (h.2 f a x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨⟨u.1.1,List.mem_append_left _ u.1.2⟩,u.2⟩),k⟩
    · obtain ⟨_,q,k⟩ := (j.2 f b x y xy r).mp z
      exact ⟨_,q.mono (fun _ _ u => ⟨⟨u.1.1,List.mem_append_right _ u.1.2⟩,u.2⟩),k⟩

/-- List-based semantics including infinite distances. -/
theorem check30 (G : Rel n) (s t : Fin n) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧ D.length^3 ≤ 68^3*n^4 ∧
      Review.Checked G H (unit n) [s] [t] := by
  obtain ⟨H,D,c,d,h⟩ := corollary30 G s t
  have eq : onePair s t = productPairs [s] [t] := by funext i j; simp [onePair,productPairs]
  rw [eq] at h
  exact ⟨H,D,c,d,Review.review (fun _ _ _ => Nat.zero_le _) h trivial (fun _ => rfl)⟩

def acceptPair (g : Matrix n) (s t : Fin n) (D : Edges n) :=
  decide (D.length^3 ≤ 136^3*n^4) && verifyFT g (unit n) s [t] D

def selectPair (g : Matrix n) (s t : Fin n) :=
  (seek (acceptPair g s t) [] (candidates g)).getD []

theorem computed7_single (g : Matrix n) (s t : Fin n) :
    let D := selectPair g s t
    let H := rel (restrict g D)
    Covers true H D ∧ D.length^3 ≤ 136^3*n^4 ∧
      Preserves (rel g) H (unit n) (rootPairs s [t]) (General true) := by
  have h : acceptPair g s t (selectPair g s t) = true := by
    unfold selectPair
    cases e : seek (acceptPair g s t) [] (candidates g) with
    | some D => exact found _ _ _ e
    | none =>
      obtain ⟨B,len,pr⟩ := theorem7_single (rel g) s t
      let M := (candidates g).filter fun e => B.contains e
      have sub : M.Sublist (candidates g) := List.filter_sublist
      have l := ((candidates_nd g).sublist sub).length_le_of_subset
        (l₂ := B) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      apply False.elim
      apply exhaustive _ _ _ e sub
      rw [List.append_nil,acceptPair,Bool.and_eq_true,decide_eq_true_eq,
        List.length_reverse,verify_spec]
      have eq : keep (rel g) M.reverse = keep (rel g) B := by
        funext i j
        apply propext
        simp [keep,M,candidates,cross_mem,rel];exact fun h _ => h
      rw [eq]
      exact ⟨Nat.le_trans (Nat.pow_le_pow_left l _) len,pr⟩
  rw [acceptPair,Bool.and_eq_true,decide_eq_true_eq,verify_spec] at h
  simp only [rel_restrict]
  exact ⟨fun _ _ k => .inl k.2,h⟩
end SubsetFT.Sharp
