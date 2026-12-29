import SubsetFT.Weighted
namespace SubsetFT.Directed
open Rect
variable {n : Nat}

def verifyFT (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n) (D : Edges n) :=
  (models n).all (compareCost g w s S D)

theorem verify_spec (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n)
    (D : Edges n) :
    verifyFT g w s S D = true ↔
      Preserves (rel g) (keep (rel g) D) w (rootPairs s S) (General true) := by
  simp only [verifyFT,List.all_eq_true,models_spec,compare_spec]
  constructor
  · intro h
    apply preserves_of_route (fun _ _ e => e.1)
    rintro f hf _ t ⟨rfl,ht⟩
    exact h f hf t ht
  · intro p f hf t ht b
    exact (p.2 f hf s t ⟨rfl,ht⟩ b).mp

def valid (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n) (D : Edges n) :=
  decide (D.length^4 ≤ 182^4*n^6*S.length^3) && verifyFT g w s S D

def selectFT (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n) :=
  (seek (valid g w s S) [] (candidates g)).getD []

theorem computed10 (g : Matrix n) (w : Cost n Nat) (s : Fin n) (S : Hit.V n)
    (nd : S.Nodup) :
    let D := selectFT g w s S
    let H := rel (restrict g D)
    Covers true H D ∧ D.length^4 ≤ 182^4*n^6*S.length^3 ∧
      Preserves (rel g) H w (rootPairs s S) (General true) := by
  have h : valid g w s S (selectFT g w s S) = true := by
    unfold selectFT
    cases e : seek (valid g w s S) [] (candidates g) with
    | some D => exact found _ _ _ e
    | none =>
      obtain ⟨H,B,cov,len,pr⟩ := theorem10 (G := rel g) (w := w)
        (fun _ _ _ => Nat.zero_le _) s S nd
      let M := (candidates g).filter fun e => B.contains e
      have sub : M.Sublist (candidates g) := List.filter_sublist
      have l := ((candidates_nd g).sublist sub).length_le_of_subset
        (l₂ := B) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      apply False.elim
      apply exhaustive _ _ _ e sub
      rw [List.append_nil,valid,Bool.and_eq_true,decide_eq_true_eq,List.length_reverse,verify_spec]
      refine ⟨Nat.le_trans (Nat.pow_le_pow_left l _) len,
        preserves_of_route (fun _ _ h => h.1) ?_⟩
      intro f hf u t ht b z
      obtain ⟨_,p,k⟩ := (pr.2 f hf u t ht b).mp z
      have inc : Sub H (keep (rel g) M.reverse) := by
        intro i j a
        have m := (cov a).resolve_right (by simp)
        exact ⟨pr.1 a,List.mem_reverse.mpr (List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,pr.1 a⟩,
            List.contains_iff_mem.mpr m⟩)⟩
      exact ⟨_,p.mono (fun _ _ h => ⟨inc h.1,h.2⟩),k⟩
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,verify_spec] at h
  simp only [rel_restrict]
  exact ⟨fun _ _ k => .inl k.2,h⟩

/-- Reconcile the directed vertex-fault theorem with the forward list
model, explicitly including the unreachable-distance case. -/
theorem check26 {A : Type} [Zero A] [Add A] [LE A] [Scale A] {G : Rel n}
    {w : Cost n A} (nn : Nonnegative G w) (s : Fin n) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Rel n, ∃ D : Edges n, Covers true H D ∧ D.length^4 ≤ 91^4*n^6*S.length^3 ∧
      Review.Checked G H w [s] S := by
  obtain ⟨H,D,c,d,h⟩ := theorem26 nn s S nd
  have eq : rootPairs s S = productPairs [s] S := by
    funext i j
    simp [rootPairs,productPairs]
  rw [eq] at h
  exact ⟨H,D,c,d,Review.review nn h trivial (fun _ => rfl)⟩
end SubsetFT.Directed
