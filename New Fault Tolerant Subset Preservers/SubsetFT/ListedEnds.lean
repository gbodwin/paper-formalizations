import SubsetFT.EndRecord
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
variable {x t : Fin n} {h : A → Nat} {D : Edges n} {m : Nat}

theorem hop {u v : Fin n} (e : F.C x u v) :
    route (F.C x) F.w v u [v] (F.w u v) :=
  ⟨e,0,⟨rfl,rfl⟩,(add_zero _).symm⟩

/-- Identify the two chosen arcs in the actual selected vertex list,
including the degenerate direct and one-interior-vertex cases. -/
theorem listed (un : Unique F.G F.w) (r : Hops F.w h)
    (b : Boundary F h x t D m) (rel : Needed F x t)
    {l} (pick : Pick (F.C x) F.w F.s t l) :
    ∃ u v a c left mid right,
      route (cut (tree F.G F.p) (.vertex x)) F.w u F.s left a ∧
      route (cut (tree F.G F.p) (.vertex x)) F.w t v right c ∧
      pre F x u ∧ post F x t v ∧ l = left ++ mid ++ v::right ∧ mid.length = m ∧
      ((mid = [] ∧ D = [(u,v)]) ∨
        ∃ i j q d, mid = i::q ∧ route (F.J t) F.w j i q d ∧ D = [(u,i),(j,v)]) := by
  obtain ⟨_,u,v,a,c,pr,po,p,_,q,_,z⟩ := b.resolve_left (fun g => g.1 rel)
  obtain ⟨left,y⟩ := walk_to_list p
  obtain ⟨right,z'⟩ := walk_to_list q
  have sub : Sub (cut (tree F.G F.p) (.vertex x)) (F.C x) :=
    fun _ _ e => ⟨F.out.1 e.1,e.2⟩
  have s := changeGraph sub y
  have t' := changeGraph sub z'
  rcases z with ⟨e,k,rfl,rfl⟩|⟨i,j,d,e,_,g,_,f,k,rfl,rfl⟩
  · refine ⟨u,v,a,c,left,[],right,y,z',pr,po,?_,rfl,.inl ⟨rfl,rfl⟩⟩
    simpa using only un (cutSub _ _) pick ⟨_,join (join s (hop (F := F) e)) t',k⟩
  obtain ⟨w,wk⟩ := walk_to_list g
  have mid := changeGraph (avoids (F := F) (belongs (dV := true) F.pos F.out rel)) wk
  refine ⟨u,v,a,c,left,i::w,right,y,z',pr,po,?_,by rw [List.length_cons,r.len wk],
    .inr ⟨i,j,w,d,rfl,wk,rfl⟩⟩
  simpa using only un (cutSub _ _) pick
    ⟨_,join (join (join s (hop (F := F) e)) mid) (join (hop (F := F) f) t'),k⟩
end SubsetFT.Costs
