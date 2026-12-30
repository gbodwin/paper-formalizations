import Tariff
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {S : List (V × V)} {G : Graph V} {w d l : Nat}

def Hit (E : Edge P V) (S : List (V × V)) (r : P) (x : V) :=
  ∃ y, (x,y) ∈ S ∧ E r x y

def Skip (E : Edge P V) (s : Rows P V) (S : List (V × V)) (r : P) (i j : Nat) :=
  ∃ x, Hit E S r x ∧ i ≤ ix E s r x ∧ ix E s r x < j

def Tight (E : Edge P V) (s : Rows P V) (S : List (V × V)) (r : P)
    (x y : V) (i j m : Nat) :=
  (x=y ∧ i=j) ∨ (E r x y ∧ i = ix E s r x ∧ j = ix E s r y ∧
    (j ≤ i+m ∨ Skip E s S r i j))

theorem compose (D : Data E s ps vs)
    (a : Tight E s S r x y i j m) (b : Tight E s S r y z j k l) :
    Tight E s S r x z i k (m+l) := by
  rcases a with ⟨rfl,rfl⟩|⟨e,ex,ey,c1⟩
  · rcases b with b|⟨f,fx,fy,c2⟩
    · exact .inl b
    exact .inr ⟨f,fx,fy,c2.imp_left (by omega)⟩
  rcases b with ⟨rfl,rfl⟩|⟨f,fy,fz,c2⟩
  · exact .inr ⟨e,ex,ey,c1.imp_left (by omega)⟩
  refine .inr ⟨D.sys.trans e f,ex,fz,?_⟩
  have := D.rise e
  have := D.rise f
  rcases c1 with le|⟨u,h,lo,hi⟩
  · rcases c2 with le'|⟨u,h,lo,hi⟩
    · exact .inl (by omega)
    exact .inr ⟨u,h,by omega,hi⟩
  exact .inr ⟨u,h,lo,by omega⟩

def Estimate (E : Edge P V) (s : Rows P V) (A : P → P → Prop)
    (S : List (V × V)) (n w : Nat) (r : P) (x y : V) (c m : Nat) :=
  ∀ i, Low E A s n r i x → ∃ j, Low E A s n r j y ∧
    w*j ≤ w*i+c ∧ (w*j = w*i+c → Tight E s S r x y i j m)

theorem chain (D : Data E s ps vs)
    (step : ∀ ⦃x y c⦄, G x y c → Estimate E s A S vs.length w r x y c 1)
    (t : Trip G x y c m) : Estimate E s A S vs.length w r x y c m := by
  induction t with
  | stay =>
    intro i h
    exact ⟨i,h,Nat.le_refl _,fun _ => .inl ⟨rfl,rfl⟩⟩
  | @go x y z a b m e _ ih =>
    intro i h
    obtain ⟨j,hj,le,eq⟩ := step e i h
    obtain ⟨k,hk,le',eq'⟩ := ih j hj
    refine ⟨k,hk,by omega,fun h => ?_⟩
    rw [Nat.add_comm m 1]
    exact compose D (eq (by omega)) (eq' (by omega))

theorem edgeCost (D : Data E s ps vs) (o : Strict A) (safe : Separated E A)
    (mem : r ∈ ps) (e : graph E A ps vs.length x y c) :
    Estimate E s A S vs.length (rate A ps vs.length r) r x y c 1 := by
  obtain ⟨q,u,rfl⟩ := e
  intro i h
  by_cases eq : q=r
  · subst q
    obtain ⟨mx,my⟩ := D.sys.support u.1
    have lo := readLow D safe mx h
    have le := Nat.mul_le_mul_left (rate A ps vs.length r) lo
    have st := unit D u
    refine ⟨_,start my,by rw [st,Nat.mul_succ]; omega,fun a => ?_⟩
    rw [st,Nat.mul_succ] at a
    have same := Nat.eq_of_mul_eq_mul_left positive (Nat.add_right_cancel a)
    exact .inr ⟨u.1,same.symm,rfl,.inl (by omega)⟩
  rcases o.total _ _ eq with early|late
  · have posq : 0 < rate A ps vs.length q := positive
    refine ⟨i,?_,by omega,by omega⟩
    rcases h with top|⟨z,mz,le,pr⟩
    · exact .inl top
    exact .inr ⟨z,mz,le,.step pr early u.1⟩
  have := costly (n := vs.length) o mem late
  exact ⟨vs.length,.inl (Nat.le_refl _),by omega,by omega⟩

theorem lifted (D : Data E s ps vs) (o : Strict A) (safe : Separated E A)
    (mem : r ∈ ps) (e : boost (graph E A ps vs.length) S x y c) :
    Estimate E s A S vs.length (rate A ps vs.length r) r x y c 1 := by
  rcases e with direct|⟨shortcut,m,t⟩
  · exact edgeCost D o safe mem direct
  intro i h
  obtain ⟨j,lo,le,g⟩ := chain (S := S) D (fun _ _ _ => edgeCost D o safe mem) t i h
  refine ⟨j,lo,le,fun eq => ?_⟩
  rcases g eq with same|⟨ed,a,b,_⟩
  · exact .inl same
  exact .inr ⟨ed,a,b,.inr ⟨x,⟨y,shortcut,ed⟩,Nat.le_of_eq a,by rw [b]; exact D.rise ed⟩⟩

end Bridge.Clean.Hop
