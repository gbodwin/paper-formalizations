import OffOwner
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}
variable {G H D : Arcs} {d e : Nat × Nat} {x y z a b : Nat} {l : Arcs}

variable {f : Nat × Nat → Nat × Nat}

def Live (H : Arcs) (f : Nat × Nat → Nat × Nat) (d : Nat × Nat) (x : Nat) :=
  x=d.2 ∨ ∃ z, (x,z)∈H ∧ f (x,z)=d ∧ ¬Connect H z x

noncomputable def jump (H D : Arcs) (f : Nat × Nat → Nat × Nat) :=
  restrict (before flat H D f) (Live H f)

theorem first (o : Owns H D f) (h : jump H D f d x y) :
    ∃ z, (x,z)∈H ∧ f (x,z)=d ∧ ¬Connect H z x ∧ Connect H z y ∧
      Must H (x,y) (x,z) := by
  have seen := o.owned.seen h.1.2.1
  have lt := h.1.2.2
  rcases h.2.1 with eq|⟨z,i,r,no⟩
  · subst x
    rcases seen with rfl|⟨_,n⟩
    · exact False.elim (Nat.lt_irrefl _ lt)
    exact False.elim (Nat.lt_asymm lt n.terminal)
  have must := (o _ i).2
  rw [r] at must
  obtain ⟨u,m,v,w,a,b,c,ne⟩ := must.need.sectionPath seen lt
  rw [List.append_assoc] at w
  obtain ⟨_,g⟩ := must.need.head w a (b.1.1.join c)
  have reach : Connect H z y := by
    have p' := b.1.1
    cases m with
    | nil => contradiction
    | cons e l =>
      have eq := (List.cons.inj g).1
      subst e
      cases p' with
      | step _ t => exact ⟨_,t⟩
  refine ⟨z,i,r,no,reach,⟨m,b.1.1⟩,?_⟩
  intro l t
  have used := must.2 _ ((a.join t).join c)
  rcases List.mem_append.mp used with k|k
  · rcases List.mem_append.mp k with j|j
    · obtain ⟨_,_,_,_,p'⟩ := a.fromEdge j
      cases p' with
      | step _ end' => exact False.elim (no ⟨_,end'⟩)
    exact j
  obtain ⟨_,_,_,p',_⟩ := c.fromEdge k
  exact False.elim (no (reach.join ⟨_,p'⟩))

theorem priorFirst (o : Owns H D f) (h : Prior (jump H D f) (· ≠ ·) d x y) :
    x=y ∨ ∃ z, (x,z)∈H ∧ f (x,z)≠d ∧ ¬Connect H z x ∧ Connect H z y := by
  induction h with
  | same => exact .inl rfl
  | step _ ne j ih =>
    obtain ⟨z,i,r,no,b,_⟩ := first o j
    rcases ih with eq|⟨u,a,c,g,t⟩
    · cases eq
      exact .inr ⟨z,i,fun e => ne (r.symm.trans e),no,b⟩
    exact .inr ⟨u,a,c,g,t.join ((direct i).join b)⟩

theorem absolute (o : Owns H D f) : Absolute (jump H D f) := by
  intro d x y e t
  obtain ⟨z,_,r,no,b,m⟩ := first o e
  rcases priorFirst o t with eq|⟨u,a,c,g,⟨_,w⟩⟩
  · subst y;exact no b
  rcases List.mem_cons.mp (m.2 _ (.step a w)) with eq|k
  · exact c (eq ▸ r)
  obtain ⟨_,_,_,p',_⟩ := w.fromEdge k
  exact g ⟨_,p'⟩

theorem acyclic (o : Owns H D f) (v : Within H (List.range n)) : DAG (jump H D f) := by
  refine ⟨fun x => count (List.range n) (fun y => Connect H y x),?_⟩
  intro d x y h
  obtain ⟨z,i,_,no,b,_⟩ := first o h
  have reach := (direct i).join b
  -- Use predecessor counts in the direction of travel.
  have vy : y∈List.range n := by
    obtain ⟨_,p'⟩ := b
    have vz := (v _ i).2
    suffices ∀ {a b l}, Path H a b l → a∈List.range n → b∈List.range n from this p' vz
    intro a b l p'
    induction p' with
    | nil => exact id
    | step m _ ih => exact fun _ => ih (v _ m).2
  apply Bridge.Clean.strict _ vy
  · exact fun a => no (b.join a)
  · exact stay _ _
  exact fun _ _ k => k.join reach


theorem extract (o : Owns H D f) (j : H.Nodup) (k' : D.Nodup)
    (v : Within H (List.range n)) (w : Within D (List.range n)) :
    ∃ T, Strong.Compare.OrdinaryDAG n D.length T ∧ Admits n D.length T ∧
      H.length+D.length ≤ T + 2*n := by
  let S := retained (table H D f) (Live H f)
  have data : Data (jump H D f) S D (List.range n) :=
    (o.owned.data j k' List.nodup_range v w).filtered _
  have full : Full S D := by
    intro d i
    exact ⟨d.2,sel.mpr ⟨List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,i,rfl⟩)),.inl rfl⟩⟩
  have g : Strong.Compare.OrdinaryDAG n D.length S.length :=
    ⟨_,_,_,_,_,_,_,data,Thick.lexStrict Online.strict Online.strict,full,
      acyclic o v,weak (absolute o) _,List.length_range,rfl,rfl⟩
  refine ⟨_,g,fromDAG g,?_⟩
  let X := select H (fun e => ¬ Internal H e)
  have subX : X.Sublist H := sub
  have u : (table X D f).Sublist (table H D f) :=
    (subX.map (fun e => (f e,e.1))).append_right _
  have subS : table X D f ⊆ S := by
    intro e i
    refine sel.mpr ⟨u.subset i,?_⟩
    rcases List.mem_append.mp i with a|a
    · obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp a
      exact .inr ⟨y,(sel.mp m).1,rfl,(sel.mp m).2⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp a
    exact .inl rfl
  have len := (u.nodup (o.owned.nodup j k')).length_le_of_subset subS
  simp only [table,List.length_append,List.length_map] at len
  have r := part H (Internal H)
  change count H (Internal H) + X.length = H.length at r
  have := twoTrees o j v
  omega

theorem upper (b : Opt n p T) : Uniform n p (T+2*n-p) := by
  intro G D j k' v w r
  subst p
  obtain ⟨H,f,t,keep,owns⟩ := assign G D
  obtain ⟨_,_,sys,e⟩ := extract owns (t.nodup j) k' (fun a i => v _ (t.subset i)) w
  have := b.2 _ sys
  exact ⟨H,t,keep,by omega⟩

theorem theorem37 (hn : 2≤n) (hp : 0<p) (fit : p≤n*n) (v : Value n p k) (b : Opt n p T) :
    T≤k+p ∧ k+p≤T+2*n ∧ T≤10*k ∧ k≤3*T := by
  obtain ⟨_,a,h⟩ := base (by omega : 0<n) hp
  have := b.2 _ (fromDAG a)
  have size : p ≤ T := by
    obtain ⟨_,_,_,_,s,ps,_,d,_,f,_,_,rfl,rfl⟩ := b.1
    have l : ps ⊆ s.map Prod.fst := by
      intro x i
      obtain ⟨y,m⟩ := f _ i
      exact List.mem_map.mpr ⟨(x,y),m,rfl⟩
    simpa using d.labels.length_le_of_subset l
  have := v.2 _ (upper b)
  have := lower (by omega) fit v.1 b.1
  have := pairs hn fit v.1
  omega
end Bridge.Clean.Offline
