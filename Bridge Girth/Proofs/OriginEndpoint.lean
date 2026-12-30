import FiniteLocal
import OriginExample
import OriginMatching
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

open Hop Hop.Core Distance Distance.Online

/-- Ordinary infinite endpoint. For finite cutoffs use FiniteScope.Optimal. -/
abbrev OrdinaryInfinity := Offline.Opt
abbrev OrderedInfinity := Strong.Opt

theorem compare {a b u : Nat} (a₀ : OrdinaryInfinity n p a)
    (b₀ : OrderedInfinity n p b) (finite : Maximum false n p k u) :
    a ≤ b ∧ a ≤ u :=
  ⟨b₀.2 _ (Offline.dominates (k:=k) a₀.1).1,finite.2 _ (Offline.dominates a₀.1).2⟩

theorem labels (d : Data E s ps vs) (f : Full s ps) : ps.length≤s.length := by
  have fit : ps ⊆ s.map Prod.fst := by
    intro x i
    obtain ⟨y,m⟩ := f _ i
    exact List.mem_map.mpr ⟨(x,y),m,rfl⟩
  simpa using d.labels.length_le_of_subset fit

theorem sizes (hn : 0<n) (hp : 0<p) (a : OrdinaryInfinity n p T) : n≤T ∧ p≤T := by
  obtain ⟨_,b,nb⟩ := Offline.base hn hp
  refine ⟨Nat.le_trans nb (a.2 _ (Offline.fromDAG b)),?_⟩
  obtain ⟨_,_,_,_,_,_,_,d,_,f,_,_,rfl,rfl⟩ := a.1
  exact labels d f

theorem firstHalf {C I : Nat} (hn : 2≤n) (hp : 0<p) (hk : 3≤k)
    (opt : Maximum false n p k T) (old : OrdinaryInfinity n p I)
    (hyp : p≤n*n → ∃ m R, Offline.Value n p R ∧ Stretch.Universal n p 2 1 m ∧ m≤C*R) :
    I ≤ T ∧ T ≤ (5940*C+3)*I := by
  refine ⟨opt.2 _ (Offline.dominates old.1).2,?_⟩
  rw [Nat.add_mul]
  by_cases fit : p≤n*n
  · obtain ⟨m,R,v,adp,cmp⟩ := hyp fit
    have ri := (Offline.theorem37 hn hp fit v old).2.2.2
    calc
      _ ≤ 1980*m := Stretch.ordinaryBound hn hp fit (by decide) adp opt.1 hk
      _ ≤ 1980*(C*(3*I)) := Nat.mul_le_mul_left _ (Nat.le_trans cmp (Nat.mul_le_mul_left _ ri))
      _ = 5940*C*I := by rw [show 5940=1980*3 by rfl];ac_rfl
      _ ≤ _ := Nat.le_add_right _ _
  have hi := (opt.1.row (by omega)).1
  have lo := (sizes (by omega) hp old).2
  omega

theorem chooseDag (hn : 0<n) (hp : 0<p) (a : OrdinaryInfinity n p T) :
    ∃ j, Strong.Compare.OrdinaryDAG n p j ∧ n≤j ∧ p≤j ∧ j≤T ∧ T≤2*j := by
  obtain ⟨i,b,nb⟩ := Offline.base hn hp
  obtain ⟨l,c,_,large⟩ := Offline.corollary42 hn hp a.1
  have aux : ∀ j, Strong.Compare.OrdinaryDAG n p j → p≤j ∧ j≤T := by
    intro j q
    refine ⟨?_,a.2 _ (Offline.fromDAG q)⟩
    obtain ⟨_,_,_,_,_,_,_,d,_,f,_,_,_,rfl,rfl⟩ := q
    exact labels d f
  by_cases small : n≤l
  · exact ⟨l,c,small,(aux l c).1,(aux l c).2,large⟩
  exact ⟨i,b,nb,(aux i b).1,(aux i b).2,by omega⟩

theorem sourceDag (hn : 0<n) (hp : 0<p) (a : OrdinaryInfinity n p T) :
    ∃ (Q W : Type) (F : Edge Q W), ∃ u l w y h D j,
      Result F u l w y n p j h D ∧ Offline.Absolute F ∧ DAG F ∧
      j≤T ∧ T≤2*j ∧ T≤262144*u.length := by
  obtain ⟨_,⟨_,_,E,_,s,ps,vs,d,_,_,dag,f,rfl,rfl,rfl⟩,nt,pt,hi,lo⟩ := chooseDag hn hp a
  have pos : 0<s.length := by omega
  obtain ⟨t,l,w,dat,abs,i,j,r,c,_,_⟩ :=
    Offline.regularize d pos (Strong.Compare.dagAbsolute d f dag)
  obtain ⟨u,L,W,Y,H,B,_,res⟩ := core dat pos nt pt i j r c
  obtain ⟨rank,up⟩ := dag
  have dt : DAG (induced E t) := ⟨rank ∘ Prod.fst,fun _ _ _ e => up e.2.2⟩
  obtain ⟨_,absolute,acyclic⟩ := Offline.thinning dat abs dt (inc u)
  exact ⟨_,_,_,u,L,W,Y,H,B,_,res,absolute,acyclic,hi,lo,by have := res.kept.2;omega⟩

end Bridge.Clean.Origin
