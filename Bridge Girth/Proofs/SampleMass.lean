import SampleEvents
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

theorem dim (D : Data E s ps vs) (r : P) :
    (row s vs r).length=mass s Prod.fst r := by
  apply Nat.le_antisymm
  · apply cardMap (f:=Prod.mk r) (sub.nodup D.vertices) (select s (fun e => e.1=r))
    · intro x i;exact sel.mpr ⟨(sel.mp i).2,rfl⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).2
  apply cardMap (f:=Prod.snd) (sub.nodup D.nd)
  · rintro ⟨q,x⟩ m
    obtain ⟨i,e⟩ := sel.mp m
    change q=r at e;subst q
    exact sel.mpr ⟨D.col _ i,i⟩
  exact fun _ i _ j e => Prod.ext ((sel.mp i).2.trans (sel.mp j).2.symm) e

theorem dimCol (D : Data E s ps vs) (x : V) :
    (select ps (fun a => inc s a x)).length=mass s Prod.snd x := by
  apply Nat.le_antisymm
  · apply cardMap (f:=fun a => (a,x)) (sub.nodup D.labels) (select s (fun e => e.2=x))
    · intro a i;exact sel.mpr ⟨(sel.mp i).2,rfl⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).1
  apply cardMap (f:=Prod.fst) (sub.nodup D.nd)
  · rintro ⟨a,y⟩ m
    obtain ⟨i,e⟩ := sel.mp m
    change y=x at e;subst y
    exact sel.mpr ⟨D.row _ i,i⟩
  exact fun _ i _ j e => Prod.ext e ((sel.mp i).2.trans (sel.mp j).2.symm)

noncomputable def pairs (s : Rows P V) (E : Edge P V) (vs : List V) (r : P) :=
  table (row s vs r) (fun x => select (row s vs r) (E r x))

theorem many (D : Data E s ps vs) (len : 2*L≤mass s Prod.fst r) :
    L*L≤(pairs s E vs r).length := by
  let l := row s vs r
  have b := lower l [()] (fun _ => ()) (E r) (by simp) (sub.nodup D.vertices)
    (by simp) (fun _ i _ j _ ne => D.sys.total (sel.mp i).2 (sel.mp j).2 ne)
  have e : l.length*(l.length-1)≤2*(pairs s E vs r).length := by
    rw [pairs,size,Nat.mul_sub,Nat.mul_one]
    rw [List.length_singleton,Nat.one_mul] at b
    change l.length*l.length≤l.length+2*total l (fun x => (select l (E r x)).length) at b
    unfold l at *;omega
  have lt : 2*L≤l.length := by rw [← dim D] at len;exact len
  have k := Nat.mul_le_mul lt (show L≤l.length-1 by omega)
  rw [Nat.mul_assoc] at k
  omega

noncomputable def others (s : Rows P V) (ps : List P) (r : P) (x : V) :=
  select ps (fun a => inc s a x ∧ r≠a)

theorem degree (D : Data E s ps vs) (len : d+1≤mass s Prod.snd x) :
    d≤(others s ps r x).length := by
  rw [← dimCol D] at len
  have a : select ps (fun a => inc s a x) ⊆ r::others s ps r x := by
    intro q i
    by_cases e : r=q
    · subst r;exact .head _
    exact .tail _ (sel.mpr ⟨(sel.mp i).1,(sel.mp i).2,e⟩)
  have := (sub.nodup D.labels).length_le_of_subset a
  rw [List.length_cons] at this;omega

theorem witnessMass (D : Data E s ps vs) (len : ∀ r∈ps, 2*L≤mass s Prod.fst r)
    (deg : ∀ x∈vs, d+1≤mass s Prod.snd x) :
    ps.length*((L*L)*(d*d)) ≤ (sheet s E ps vs).length := by
  let F := fun r (z : V × V) => table (others s ps r z.1) (fun _ => others s ps r z.2)
  let l := table ps (fun r => table (pairs s E vs r) (F r))
  have nd : l.Nodup := tableND D.labels (fun _ _ => tableND
    (tableND (sub.nodup D.vertices) (fun _ _ => sub.nodup (sub.nodup D.vertices)))
    (fun _ _ => tableND (sub.nodup D.labels) (fun _ _ => sub.nodup D.labels)))
  have low : ps.length*((L*L)*(d*d))≤l.length := by
    apply tableMin
    intro r i
    apply Nat.le_trans (Nat.mul_le_mul_right _ (many D (len _ i)))
    apply tableMin
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := member.mp m
    apply Nat.le_trans (Nat.mul_le_mul_right _ (degree (r:=r) D (deg x (sel.mp a).1)))
    apply tableMin
    exact fun _ _ => degree D (deg y (sel.mp (sel.mp b).1).1)
  apply Nat.le_trans low
  apply cardMap (f:=fun z => (z.2.2.1,z.2.2.2,z.1,z.2.1)) nd
  · rintro ⟨r,⟨x,y⟩,a,b⟩ m
    obtain ⟨_,j⟩ := member.mp m
    obtain ⟨u,v⟩ := member.mp j
    obtain ⟨i,k⟩ := member.mp v
    exact (entries D).mpr ⟨(sel.mp i).2.1,(sel.mp k).2.1,(sel.mp i).2.2,
      (sel.mp k).2.2,(sel.mp (member.mp u).2).2⟩
  rintro ⟨r,w,a,b⟩ _ ⟨q,v,i,j⟩ _ e
  simp at e;obtain ⟨rfl,rfl,rfl,rfl⟩ := e;rfl
end Bridge.Clean.Sampling
