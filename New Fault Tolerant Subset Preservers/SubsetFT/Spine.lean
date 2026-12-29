import SubsetFT.Segment
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

theorem clip {D : A} (P : Fin n → Prop) (H : Rel n)
    (easy : ∀ y, P y → ∃ d, Walk H w s y d ∧ d ≤ D ∧
      ∀ a, Walk G w s y a → d ≤ a)
    (pd : 0 ≤ D) (q : Walk G w s t a) :
    ∃ (u : Fin n) (b c : A) (i j : Fin n),
      Walk (fun x y => H x y ∨ (G x y ∧ x = i ∧ y = j)) w s u b ∧
      Walk (avoid G P) w u t c ∧ b+c ≤ a ∧ (b ≤ D ∨ ∃ i j, G i j ∧ b ≤ D+w i j) := by
  induction q with
  | nil => exact ⟨s,0,0,s,s,.nil,.nil,by rw [add_zero];exact le_refl _,.inl pd⟩
  | @step x y d q e ih =>
    by_cases hy : P y
    · obtain ⟨b,hb,le,k⟩ := easy y hy
      exact ⟨y,b,0,y,y,hb.mono (fun _ _ h => .inl h),.nil,by rw [add_zero];exact k _ (.step q e),.inl le⟩
    by_cases hx : P x
    · obtain ⟨b,hb,le,k⟩ := easy x hx
      exact ⟨y,_,0,x,y,.step (hb.mono (fun _ _ h => .inl h)) (.inr ⟨e,rfl,rfl⟩),
        .nil,by rw [add_zero];exact (shift _ _ _).mpr (k _ q),.inr ⟨_,_,e,(shift _ _ _).mpr le⟩⟩
    obtain ⟨u,b,c,i,j,l,r,le,k⟩ := ih
    exact ⟨u,b,_,i,j,l,.step r ⟨e,hx,hy⟩,by rw [← assoc];exact (shift _ _ _).mpr le,k⟩

namespace Plan
variable {F : Plan n A}
theorem initialTrip (F : Plan n A) (x t : Fin n) (P : A → A → Prop)
    (cap : ∀ i a b, Best F.G F.w F.s x i →
      (a ≤ i ∨ ∃ u v, F.C x u v ∧ a ≤ i+F.w u v) → P a b) :
    F.goal x t [] ∨ (F.anc x t ∧ ∃ Z, Z.length ≤ 2 ∧ F.Trip x t P Z) := by
  by_cases rel : Relevant F.G (tree F.G F.p) F.w F.s t (.vertex x)
  · have xt := belongs (dV := true) F.pos F.out rel
    refine .inr ⟨xt,?_⟩
    obtain ⟨d,_,sx,_,_⟩ := xt
    let T := tree F.G F.p
    let H := cut T (.vertex x)
    let C := F.C x
    let A' := fun y => ∃ i, Best F.G F.w F.s y i ∧ i ≤ d ∧ Walk H F.w F.s y i
    let B := fun y => Via F.G T F.w y t (.vertex x)
    obtain ⟨_,q⟩ := rel.1
    obtain ⟨a,h⟩ := shortest (fun _ _ e => F.pos e.1) q
    obtain ⟨u,i,b,i₁,i₂,l,r,k,lim⟩ := clip A' H (fun _ hy => by
      obtain ⟨_,opt,le,p⟩ := hy
      exact ⟨_,p,le,fun _ w => opt.2 (w.mono (cutSub _ _))⟩) (sx.1.ge F.pos) h.1
    obtain ⟨v,j,m,j₂,j₁,r',mid,k'⟩ := trim B (rev H) (fun _ _ hy w => by
      obtain ⟨_,opt,p⟩ := hy
      exact ⟨_,p.flip,opt.2 (w.flip.mono (fun _ _ e => e.1.1))⟩) r.flip
    have off : ∀ y, y ≠ x → ¬A' y → ¬B y → ¬F.anc y t := by
      intro y ne no nb yt
      have xt' := belongs (dV := true) F.pos F.out rel
      rcases xt'.compare yt with xy|yx
      · exact nb (after xy yt ne)
      obtain ⟨g,z,sy,r,dx⟩ := yx
      have eq := sx.unique dx
      have le : g ≤ d := by rw [eq];exact grow ((r.mono F.out.1).ge F.pos)
      apply no
      refine ⟨_,sy,le,?_⟩
      apply Classical.byContradiction
      intro bad
      obtain ⟨g',b',sx',_,_,l',eq'⟩ := split_best F.out.1 sy (F.out.2 sy) (H := H)
        (fun a b e miss => vertexMark x a b (fun ok => miss ⟨e,ok⟩)) bad
      have := sx'.unique sx
      rw [this] at eq'
      exact ne (walkZero F.pos (l'.mono F.out.1)
        (leftShift.mp (by rw [add_zero];rw [← eq'];exact le))).symm
    have w : Walk (F.J t) F.w u v m := by
      apply mid.flip.mono
      intro y z e
      exact ⟨e.1.1.1,off y e.1.1.2.1 e.1.2.1 e.2.2,off z e.1.1.2.2 e.1.2.2 e.2.1⟩
    let Z : Edges n := [(i₁,i₂),(j₁,j₂)]
    have left : Walk (F.store x Z) F.w F.s u i := by
      apply l.mono
      rintro a b (e|⟨e,rfl,rfl⟩)
      · exact ⟨⟨F.out.1 e.1,List.mem_append_right _ (F.ct _ _ e.1)⟩,e.2⟩
      · exact ⟨⟨e.1,by simp [Z]⟩,e.2⟩
    have right : Walk (F.store x Z) F.w v t j := by
      apply r'.flip.mono
      rintro a b (e|⟨e,rfl,rfl⟩)
      · exact ⟨⟨F.out.1 e.1,List.mem_append_right _ (F.ct _ _ e.1)⟩,e.2⟩
      · exact ⟨⟨e.1.1,by simp [Z]⟩,e.1.2⟩
    refine ⟨Z,Nat.le_refl _,u,v,i,m,j,left,w,right,⟨?_,?_⟩,cap d i m sx lim⟩
    · exact ((left.mono forget).append (w.mono (avoids (belongs (dV := true) F.pos F.out rel)))).append
        (right.mono forget)
    intro _ z
    rw [assoc,comm m j]
    exact le_trans (leftShift.mpr k') (le_trans k (h.2 z))
  left
  rintro _ ⟨_,q,k⟩
  have ok : Via F.G (tree F.G F.p) F.w F.s t (.vertex x) :=
    Classical.byContradiction (fun bad => rel ⟨⟨_,q⟩,bad⟩)
  obtain ⟨_,r,le⟩ := ok.route q F.out.1 F.ct
  exact ⟨_,r,le_trans le k⟩
end Plan
end SubsetFT.Path
