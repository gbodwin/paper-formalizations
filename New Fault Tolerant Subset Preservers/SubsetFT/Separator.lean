import SubsetFT.Decomposition
namespace SubsetFT.Select
open Std Scale
variable {n : Nat} {s t x y z r : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p : Fin n → Fin n}

def Side (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n) (r z y : Fin n) :=
  let B := Below G w s p
  ¬B y z ∧ ∃ x, B r x ∧ B x z ∧ tree G p x y ∧ B x y

theorem side_unique (h : Side G w s p r z x)
    (k : Side G w s p r z y) (xy : Below G w s p x y) : x = y := by
  obtain ⟨a,b,c,d,best⟩ := xy
  cases d with
  | nil => rfl
  | @step u v d q e =>
    obtain ⟨_,i,_,iz,g,_⟩ := k
    have eq := e.2.symm.trans g.2
    subst i
    have xu : Below G w s p x u := by
      refine ⟨_,_,c,q,c.1.append (q.mono (fun _ _ e => e.1)),?_⟩
      intro _ m
      rw [← assoc] at best
      exact (shift _ _ _).mp (best.2 (.step m e.1))
    exact False.elim (h.1 (xu.trans iz))

theorem side_cover (rz : Below G w s p r z) (rt : Below G w s p r t)
    (outside : ¬ Below G w s p t z) :
    ∃ y, Side G w s p r z y ∧ Below G w s p y t := by
  obtain ⟨a,b,h,q,m⟩ := rt
  induction q with
  | nil => exact False.elim (outside rz)
  | @step u v d q e ih =>
    rw [← assoc] at m
    have b : Best G w s u (a+d) :=
      ⟨h.1.append (q.mono (fun _ _ j => j.1)),fun _ g => (shift _ _ _).mp (m.2 (.step g e.1))⟩
    have ru : Below G w s p r u := ⟨_,_,h,q,b⟩
    have uv : Below G w s p u v := ⟨_,_,b,singleArc e,m⟩
    by_cases uz : Below G w s p u z
    · exact ⟨v,⟨outside,u,ru,uz,e,uv⟩,selfEnd uv⟩
    obtain ⟨y,k,f⟩ := ih uz b
    exact ⟨y,k,f.trans uv⟩

/-- Structural part of 12 for each rooted subtree. Follow vertices with
strictly more than half of that subtree. The runtime assertion is external. -/
theorem separator12 (pos : Positive G w) (root : Below G w s p r r) :
    let B := Below G w s p
    let N := fun x => (branch G w s p x).length
    ∃ z, B r z ∧
      (∀ t, B r t → ¬B t z → ∃ y, Side G w s p r z y ∧ B y t) ∧
      (∀ y, Side G w s p r z y → 2*N y ≤ N r ∧ ∀ t, B y t → ¬B t z) ∧
      ∀ x y t, Side G w s p r z x → Side G w s p r z y → B x t → B y t → x = y := by
  intro B N
  let P := fun x k => B r x ∧ N r < 2*N x ∧ k = N x
  have pr : 0 < N r := List.length_pos_of_mem (member_branch.mpr root)
  obtain ⟨z,_,_,⟨rz,hz,rfl⟩,le⟩ := minimum (List.finRange n) P
    (fun _ _ c a => ⟨c,a,fun _ b => Nat.le_of_eq (a.2.2.trans b.2.2.symm)⟩)
    ⟨r,List.mem_finRange _,_,root,by omega,rfl⟩
  refine ⟨z,rz,fun _ h => side_cover rz h,?_,?_⟩
  · rintro y ⟨no,x,rx,_,_,xy⟩
    refine ⟨?_,fun _ yt tz => no (yt.trans tz)⟩
    apply Nat.le_of_not_gt
    intro hy
    have ry := rx.trans xy
    have compare : B y z ∨ B z y := by
      by_cases common : ∃ i, B y i ∧ B z i
      · obtain ⟨_,a,b⟩ := common
        exact a.compare b
      have nd : (branch G w s p y ++ branch G w s p z).Nodup :=
        List.pairwise_append.mpr ⟨branch_nd,branch_nd,fun _ a j b e =>
          common ⟨j,member_branch.mp (e ▸ a),member_branch.mp b⟩⟩
      have sub : branch G w s p y ++ branch G w s p z ⊆ branch G w s p r := by
        intro i hi
        apply member_branch.mpr
        rcases List.mem_append.mp hi with a|a
        · exact ry.trans (member_branch.mp a)
        exact rz.trans (member_branch.mp a)
      have e := nd.length_le_of_subset sub
      rw [List.length_append] at e
      unfold N at *
      omega
    have zy := compare.resolve_left no
    have ne : z ≠ y := fun e => no (e ▸ selfEnd rz)
    exact Nat.not_le_of_gt (strict pos zy ne) (le y (List.mem_finRange _) _ ⟨ry,hy,rfl⟩)
  intro x y t a b xt yt
  rcases xt.compare yt with h|h
  · exact side_unique a b h
  exact (side_unique b a h).symm
end SubsetFT.Select
