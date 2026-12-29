import SubsetFT.Block
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

namespace Plan
variable {F : Plan n A}

def restricted (X : Hit.V n) (f : Fault n) := f = .ok ∨ ∃ x, x ∈ X ∧ f = .vertex x

theorem finish (F : Plan n A) {Z : Edges n}
    (ok : ∀ x, x ∈ X → ∀ t, t ∈ S → F.goal x t Z) :
    Preserves F.G (keep F.G (Z ++ F.H)) F.w (rootPairs F.s S) (restricted X) := by
  apply preserves_of_route (fun _ _ e => e.1)
  rintro f (rfl|⟨x,hx,rfl⟩) i t ⟨rfl,ht⟩ b h
  · obtain ⟨_,q,k⟩ := h
    obtain ⟨_,opt⟩ := shortest F.pos (q.mono (cutSub _ _))
    exact ⟨_,(F.out.2 opt).mono (fun _ _ e => ⟨⟨F.out.1 e,
      List.mem_append_right _ (F.ct _ _ e)⟩,trivial⟩),
      le_trans (opt.2 (q.mono (cutSub _ _))) k⟩
  exact ok x hx t ht b h

/-- Proposition 25, even for arbitrary distinct faults in T(y).
H need only contain the original root tree. -/
theorem proposition25 (F : Plan n A) (y : Fin n) (X S : Hit.V n)
    (nx : X.Nodup) (nd : S.Nodup) (below : ∀ x, x ∈ X → F.anc y x) :
    let N := (branch F.G F.w F.s F.p y).length
    ∃ Z : Edges n, Z.length^4 ≤ 588^4*N^4*S.length^3*X.length^2 ∧
      Preserves F.G (keep F.G (Z ++ F.H)) F.w (rootPairs F.s S) (restricted X) := by
  let W := branch F.G F.w F.s F.p y
  have sub : X ⊆ W := fun x h => member_branch.mpr (below x h)
  obtain ⟨Z,l,k⟩ := block F W X S nd (nx.length_le_of_subset sub) (fun _ _ => True)
    (fun x hx _ _ _ => .inr (fun _ _ _ xy _ _ => member_branch.mpr ((below x hx).trans xy)))
  exact ⟨Z,l,F.finish (fun x h t ht => k x h t ht trivial)⟩

end Plan

noncomputable def unweighted (G : Rel n) (s : Fin n) (p : Fin n → Fin n) (H : Edges n)
    (out : Out G (tree G p) (unit n) s) (ct : ∀ i j, tree G p i j → (i,j) ∈ H) : Plan n Nat :=
  ⟨G,unit n,s,p,H,positive G,out,ct⟩

open Classical in
noncomputable def strip (G : Rel n) (s : Fin n) (p : Fin n → Fin n) (y : Fin n)
    (endAt : Option (Fin n)) :=
  (branch G (unit n) s p y).filter fun v =>
    decide (∀ z, endAt = some z → ¬Below G (unit n) s p z v)

theorem strip_mem {z : Option (Fin n)} :
    v ∈ strip G s p y z ↔ Below G (unit n) s p y v ∧
      ∀ u, z = some u → ¬Below G (unit n) s p u v := by
  simp [strip,member_branch]

theorem up (h : Below G (unit n) s p x y) : level G s x ≤ level G s y := by
  obtain ⟨_,_,_,k⟩ := onPath h
  rw [rank k];omega

/-- Lemma 28. The optional marker is absent at the last blocks.
The demand predicate requires an optimal split already connected at
both ends in H₀. Its partial detour has b+1 vertices. -/
theorem lemma28 (out : Out G (tree G p) (unit n) s)
    (ct : ∀ i j, tree G p i j → (i,j) ∈ H)
    (y : Fin n) (z : Option (Fin n)) (L : Nat) (X S : Hit.V n)
    (nx : X.Nodup) (nd : S.Nodup) (size : X.length ≤ L)
    (hx : ∀ x, x ∈ X → Below G (unit n) s p y x ∧ level G s x < level G s y + L)
    (hz : ∀ u, z = some u → level G s y + 2*L ≤ level G s u) :
    let F := unweighted G s p H out ct
    let W := strip G s p y z
    ∃ Z : Edges n, Z.length^4 ≤ 588^4*W.length^4*S.length^3*L^2 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S →
        F.Trip x t (fun a b => a ≤ level G s x + 1 ∧ b+1 < L) [] → F.goal x t Z := by
  intro F W
  have sub : X ⊆ W := by
    intro x h
    obtain ⟨d,e⟩ := hx x h
    refine strip_mem.mpr ⟨d,?_⟩
    intro u eq k
    have := up k
    have := hz u eq
    omega
  let P := fun x t => F.Trip x t (fun a b => a ≤ level G s x + 1 ∧ b+1 < L) []
  obtain ⟨Z,l,k⟩ := F.block W X S nd (nx.length_le_of_subset sub) P (by
    intro x h t _ tr
    left
    by_cases xt : F.anc x t
    · obtain ⟨u,v,a,b,c,i,m,r,opt,la,lb⟩ := tr
      refine .inr ⟨xt,u,v,a,b,c,i,m,r,opt,?_⟩
      intro j d anc q le
      obtain ⟨yx,k⟩ := hx x h
      refine strip_mem.mpr ⟨yx.trans anc,?_⟩
      intro u eq bad
      have := hz u eq
      have := up bad
      obtain ⟨_,_,_,sj⟩ := onPath (show Below G (unit n) s p x j from anc)
      have := sj.2 q
      rw [rank sj] at *
      omega
    left
    rintro _ ⟨_,q,le⟩
    obtain ⟨_,w,k⟩ := Plan.easy (Z := []) xt q
    exact ⟨_,w,Nat.le_trans k le⟩)
  exact ⟨Z,Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)),k⟩
end SubsetFT.Path
