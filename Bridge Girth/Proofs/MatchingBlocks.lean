import MatchingOrient
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

theorem idx {a b : P} {s : List P} (i : a∈s) (j : b∈s)
    (e : s.idxOf a=s.idxOf b) : a=b := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr i)
  have g := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr j)
  simp only [e] at h
  exact h.symm.trans g

variable {ps L R B : List P} {a b c : X → P}

theorem embed (d : Fan.Induced ps t a b c) (z : l.Sublist t)
    (first : ∀ i∈l, a i∈L) (last : ∀ i∈l, b i∈R) (color : ∀ i∈l, c i∈B)
    (le : L.length+R.length≤n) (co : B.length≤n) :
    Graph n l (fun i => L.idxOf (a i)) (fun i => L.length+R.idxOf (b i))
      (fun i => B.idxOf (c i)) := by
  have aa := fun i q => List.idxOf_lt_length_iff.mpr (first i q)
  have bb := fun i q => List.idxOf_lt_length_iff.mpr (last i q)
  have cc := fun i q => List.idxOf_lt_length_iff.mpr (color i q)
  refine ⟨z.nodup d.nd,?_,?_,?_⟩
  · intro i q
    have := aa i q
    have := bb i q
    have := cc i q
    omega
  · intro i q
    have := aa i q
    omega
  intro i u j v r w h x y
  simp only [touches] at x y
  have eq := idx (color i u) (color j v) h
  have e := idx (first i u) (first r w) (x.resolve_right (by have := aa r w;omega))
  have e' := idx (last j v) (last r w)
    (Nat.add_left_cancel (y.resolve_left (by have := aa j v;omega)))
  have p := z.subset u
  have q := z.subset v
  have s := z.subset w
  obtain ⟨k,m,g,o,f⟩ := d.exactTri (a r) (b r) (c i)
    ⟨⟨i,p,e,rfl⟩,⟨j,q,e',eq.symm⟩,⟨r,s,rfl,rfl⟩⟩
  have kr := d.ab k m r s g o
  exact ⟨(d.ac i p k m (e.trans g.symm) f.symm).trans kr,
    (d.bc j q k m (e'.trans o.symm) (eq.symm.trans f.symm)).trans kr⟩

theorem twoBlocks (d : Fan.Induced ps t a b c) (cap : ps.length≤k*m) :
    ∃ (L R : List P) (l : List X), L.length≤m ∧ R.length≤m ∧ l.Sublist t ∧
      (∀ i∈l, a i∈L) ∧ (∀ i∈l, b i∈R) ∧ t.length≤k*(k*l.length) := by
  obtain ⟨L,w,hl,j,f,x⟩ := pickBlock (u:=a) (fun _ q => (d.mem _ q).1) cap
  obtain ⟨R,l,hr,u,g,y⟩ := pickBlock (u:=b) (fun _ q => (d.mem _ (j.subset q)).2.1) cap
  exact ⟨L,R,l,hl,hr,u.trans j,fun _ q => f _ (u.subset q),g,
    Nat.le_trans x (Nat.mul_le_mul_left k y)⟩

theorem factor (hn : 2≤n) : Fan.rs n≤9*M n := by
  obtain ⟨P,X,ps,t,a,b,c,p,e,d⟩ := (Fan.rs_spec n).1
  obtain ⟨L,R,l,u,v,z,i,j,h⟩ := twoBlocks d (show ps.length≤3*(n/2) by omega)
  have r := embed d z i j (fun _ w => (d.mem _ (z.subset w)).2.2) (n:=n)
    (by omega) (by omega)
  have := (spec n).2 l.length ⟨X,l,_,_,_,rfl,r⟩
  omega

theorem theorem27 (hn : 0<n) (hp : 2≤p) (u : Origin.OrdinaryInfinity n p T) :
    T≤54*M p + 4*n := by
  have := Origin.Display.theorem27 hn (by omega) u
  have := factor hp
  omega

theorem corollary82 (hn : 2≤n) (b : Maximum false n p 3 T) : T≤27*M n + 2*p := by
  have := Origin.Display.corollary82 b
  have := factor hn
  omega
end Bridge.Clean.Matching
