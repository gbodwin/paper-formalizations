import SubsetFT.ListedEnds
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

open Select Review
variable {x t y : Fin n} {z : Option (Fin n)} {h : A → Nat} {D : Edges n} {m : Nat}

open Classical in
noncomputable def region (F : Plan n A) (y : Fin n) (z : Option (Fin n)) :=
  (F.area y).filter fun i => decide (∀ v, z = some v → ¬F.anc v i)

theorem mem_region {i : Fin n} : i ∈ region F y z ↔
    F.anc y i ∧ ∀ v, z = some v → ¬F.anc v i := by
  simp [region,member_branch,area,anc]

/-- Only the part after the last re-entry must be local. -/
theorem recorded (r : Hops F.w h) (b : Boundary F h x t D m)
    (has : D ⊆ F.H) (short : m < L)
    (yx : F.anc y x) (near : level F.G F.s x < level F.G F.s y + L)
    (far : ∀ v, z = some v → level F.G F.s y + 2*L ≤ level F.G F.s v) :
    F.Can x t (region F y z) := by
  have sub : Sub (cut (tree F.G F.p) (.vertex x)) (F.store x []) :=
    fun _ _ e => ⟨⟨F.out.1 e.1,List.mem_append_right _ (F.ct _ _ e.1)⟩,e.2⟩
  rcases b with ⟨no,_,_⟩|⟨need,u,v,a,c,pr,_,l,bu,q,_,b⟩
  · left
    rintro _ ⟨_,w,k⟩
    have via : Via F.G (tree F.G F.p) F.w F.s t (.vertex x) :=
      Classical.byContradiction (fun g => no ⟨⟨_,w⟩,g⟩)
    obtain ⟨_,p,d⟩ := via.route w F.out.1 F.ct
    exact ⟨_,p,le_trans d k⟩
  rcases b with ⟨e,best,rfl,_⟩|⟨i,j,d,e,_,mid,_,g,best,rfl,rfl⟩
  · left
    rintro _ ⟨_,w,le⟩
    have p := Walk.step (l.mono sub) (show F.store x [] u v from
      ⟨⟨e.1,List.mem_append_right _ (has List.mem_cons_self)⟩,e.2⟩)
    exact ⟨_,p.append (q.mono sub),le_trans (best.2 w) le⟩
  refine .inr ⟨belongs (dV := true) F.pos F.out need,i,j,a+F.w u i,d,F.w j v+c,
    .step (l.mono sub) ⟨⟨e.1,List.mem_append_right _ (has List.mem_cons_self)⟩,e.2⟩,mid,
    (singleArc (H := F.store x []) (w := F.w) (s := j) (u := v)
      ⟨⟨g.1,List.mem_append_right _ (has (by simp))⟩,g.2⟩).append (q.mono sub),best,?_⟩
  intro w cost xw p le
  refine mem_region.mpr ⟨yx.trans xw,?_⟩
  intro i eq bad
  have bound := r.mono le
  rw [r.add,r.add,r.one,← rank (r.opt bu)] at bound
  have up := r.up pr.1
  have deep := r.up bad
  have := far i eq
  obtain ⟨_,_,_,_,bw⟩ := xw
  have := (r.opt bw).2 (r.lower p)
  rw [rank (r.opt bw)] at deep
  omega
end SubsetFT.Costs
