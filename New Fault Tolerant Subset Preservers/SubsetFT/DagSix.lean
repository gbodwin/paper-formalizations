import SubsetFT.ExactConnector
namespace SubsetFT.Unlabelled
open Std Scale
variable {n : Nat} {G : Rel n}
theorem equivalence : Attach.Shape true G ↔ DAG G := by
  constructor
  · intro shape u v e q
    obtain ⟨f,h⟩ := shape.1 rfl
    obtain ⟨_,z⟩ := q
    have mono : ∀ {x d}, Walk G (Rect.unit _) v x d → f v ≤ f x := by
      intro x d w
      induction w with
      | nil => exact Nat.le_refl _
      | step _ t ih => exact Nat.le_trans ih (Nat.le_of_lt (h _ _ t))
    exact Nat.not_lt_of_ge (mono z) (h u v e)
  exact fun dag => ⟨fun _ => ⟨rank G,fun _ _ e => strict dag e⟩,by simp⟩

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
theorem two (nn : Nonnegative G w) (dag : DAG G) (s t : Fin n) :
    ∃ H, AtMost true H (4*n) ∧ Preserves G H w (productPairs [s,t] [s,t]) (General true) := by
  have aux : ∀ u v, (Reach G v u → v = u) →
      ∃ H, AtMost true H (4*n) ∧ Preserves G H w (productPairs [u,v] [u,v]) (General true) := by
    intro u v back
    obtain ⟨H,len,k⟩ := joint nn dag u v
    refine ⟨H,len,preserves_of_route k.1 ?_⟩
    intro f hf x y demand b q
    have diag : ∀ z, Within (cut G f) w z z b → Within (cut H f) w z z b := by
      rintro z ⟨c,r,hc⟩
      have nonnegWalk : ∀ {z2 c}, Walk (cut G f) w z z2 c → 0 ≤ c := by
        intro z2 c walk
        induction walk with
        | nil => exact le_refl _
        | step _ e ih => exact le_trans ih (grow (nn e.1))
      exact ⟨0,.nil,le_trans (nonnegWalk r) hc⟩
    simp [productPairs] at demand
    rcases demand with ⟨rfl|rfl,rfl|rfl⟩
    · exact diag _ q
    · exact (k.2 f hf _ _ ⟨rfl,rfl⟩ _).mp q
    · obtain ⟨_,r,h⟩ := q
      have a := back (reach (r.mono (cutSub _ _)))
      subst y
      exact diag _ ⟨_,r,h⟩
    exact diag _ q
  by_cases e : Reach G s t
  · exact aux s t (fun h => anti dag h e)
  have eq : productPairs [s,t] [s,t] = productPairs [t,s] [t,s] := by
    funext i j
    simp [productPairs,or_comm]
  rw [eq]
  exact aux t s (fun h => False.elim (e h))

theorem signedTwo [Neg A] (inv : ∀ x : A, x + -x = 0) (dag : DAG G) (w : Cost n A)
    (s t : Fin n) :
    ∃ H, AtMost true H (4*n) ∧ Preserves G H w (productPairs [s,t] [s,t]) (General true) := by
  obtain ⟨_,nn⟩ := reweight inv dag w
  obtain ⟨H,le,k⟩ := two nn dag s t
  exact ⟨H,le,removeTax dag k⟩
end SubsetFT.Unlabelled
