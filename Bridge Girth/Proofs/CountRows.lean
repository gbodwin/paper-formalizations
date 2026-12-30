import CountTuples
set_option autoImplicit false
namespace Bridge.Clean.Budget
open Wing.Option FiniteScope
open scoped Classical
variable {P V X Y : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
    {ps : List P} {vs : List V} {n p T k a b : Nat} {o : Bool}
open Sampling
variable {l : List X} {j : Nat}

theorem rowBound (D : Data E s ps vs) (h : Excludes E All 2)
    (lo : ∀ r∈ps, j+1≤mass s Prod.fst r) : ps.length*j^2≤2*vs.length^2 := by
  let F := fun r => select vs (fun x => inc s r x)
  let a := table ps (fun r => duo (F r))
  let b := table vs (fun _ => table vs (fun _ => [true,false]))
  let f := fun z : P × V × V => (z.2.1,z.2.2,decide (E z.1 z.2.1 z.2.2))
  have u : ps.length*j^2≤a.length := tableMin (fun r i => twoMin (by
    have w := lo _ i
    rw [← dim D] at w
    exact w))
  have info : ∀ r x y, (r,x,y)∈a → x∈vs ∧ y∈vs ∧ (E r x y ∨ E r y x) := by
    intro r x y m
    obtain ⟨i,k,t⟩ := twoMem (sub.nodup D.vertices) (member.mp m).2
    exact ⟨(sel.mp i).1,(sel.mp k).1,D.sys.total (sel.mp i).2 (sel.mp k).2 t⟩
  have bound : b.length=2*vs.length^2 := by
    simp [b,Sampling.size,Dye.const,Nat.pow_two]
    ac_rfl
  rw [← bound]
  apply Nat.le_trans u
  apply cardMap (f:=f) (tableND D.labels (fun _ _ => duoND (sub.nodup D.vertices)))
  · rintro ⟨r,x,y⟩ m
    obtain ⟨i,l,_⟩ := info r x y m
    exact member.mpr ⟨i,member.mpr ⟨l,by simp;exact Classical.em _⟩⟩
  rintro ⟨r,x,y⟩ i ⟨t,w,v⟩ k e
  simp only [f,Prod.mk.injEq,decide_eq_decide] at e
  obtain ⟨rfl,rfl,e⟩ := e
  have l := (info r x y i).2.2
  have g := (info t x y k).2.2
  have a : r=t := by
    by_cases z : E r x y
    · exact single h z (e.mp z)
    exact single h (l.resolve_left z) (g.resolve_left (fun b => z (e.mpr b)))
  rw [a]

theorem colBound (D : Data E s ps vs) (h : Excludes E All 2)
    (lo : ∀ x∈vs, j+2≤mass s Prod.snd x) : vs.length*j^3≤ps.length^3 := by
  let F := fun x => select ps (fun r => inc s r x)
  let a := table vs (fun x => trio (F x))
  let b := table ps (fun _ => table ps (fun _ => ps))
  have u : vs.length*j^3≤a.length := tableMin (fun x i => threeMin (by
    have w := lo _ i
    rw [← dimCol D] at w
    exact w))
  have info : ∀ x r t u, (x,r,t,u)∈a →
      r∈F x ∧ t∈F x ∧ u∈F x ∧ r≠t ∧ r≠u ∧ t≠u :=
    fun _ _ _ _ m => threeMem (sub.nodup D.labels) (member.mp m).2
  have bound : b.length=ps.length^3 := by simp [b,Sampling.size,Dye.const,Nat.pow_succ];ac_rfl
  rw [← bound]
  apply Nat.le_trans u
  apply cardMap (f:=Prod.snd) (tableND D.vertices (fun _ _ => trioND (sub.nodup D.labels)))
  · rintro ⟨x,r,t,u⟩ m
    obtain ⟨i,j,k,_⟩ := info x r t u m
    exact member.mpr ⟨(sel.mp i).1,member.mpr ⟨(sel.mp j).1,(sel.mp k).1⟩⟩
  rintro ⟨x,r,t,u⟩ i ⟨y,w⟩ k e
  change (r,t,u)=w at e
  subst w
  obtain ⟨l,m,n,a,b,c⟩ := info x r t u i
  obtain ⟨l',m',n',_⟩ := info y r t u k
  have z := three D h a b c (sel.mp l).2 (sel.mp m).2 (sel.mp n).2
    (sel.mp l').2 (sel.mp m').2 (sel.mp n').2
  rw [z]
end Bridge.Clean.Budget
