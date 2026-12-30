import MatchingCut
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

def left (f g : X → Nat) (c : Nat → Bool) (i : X) := if c (f i) then f i else g i
def right (f g : X → Nat) (c : Nat → Bool) (i : X) := if c (f i) then g i else f i

theorem orient (d : Graph n t f g h) :
    ∃ (c : Nat → Bool) (l : List X) (a b : X → Nat),
      l.Sublist t ∧ t.length≤2*l.length ∧ Graph n l a b h ∧
      (∀ i∈l, c (a i)=true ∧ c (b i)=false) ∧
      ∀ i∈l, (a i=f i ∧ b i=g i) ∨ (a i=g i ∧ b i=f i) := by
  obtain ⟨c,len⟩ := cut d.simple (n:=n) (fun _ m =>
    ⟨(d.vertices _ m).1,(d.vertices _ m).2.1⟩)
  let l := select t (split f g c)
  have inc : l.Sublist t := sub
  have contact : ∀ i x, touches (left f g c) (right f g c) i x → touches f g i x := by
    intro i x
    cases a : c (f i) <;> simp [touches,left,right,a,or_comm]
  refine ⟨c,l,left f g c,right f g c,inc,len,⟨inc.nodup d.nd,?_,?_,?_⟩,?_,?_⟩
  · intro i m
    have ⟨v,w,z⟩ := d.vertices _ (inc.subset m)
    cases a : c (f i) <;> simp [left,right,a,v,w,z]
  · intro i m
    have ne := d.simple _ (inc.subset m)
    cases a : c (f i) <;> simp [left,right,a,ne,Ne.symm ne]
  · intro i u j v q w e x y
    have r := contact _ _ x
    have s := contact _ _ y
    cases a : c (f q) with
    | true =>
      simp only [left,right,a,ite_true] at r s
      exact d.induced i (inc.subset u) j (inc.subset v) q (inc.subset w) e r s
    | false =>
      simp [left,right,a] at r s
      exact (d.induced j (inc.subset v) i (inc.subset u) q (inc.subset w) e.symm s r).symm
  · intro i m
    have x := (sel.mp m).2
    cases a : c (f i) <;> cases b : c (g i) <;> simp [left,right,split,a,b] at x ⊢
  intro i _
  cases a : c (f i) <;> simp [left,right,a]

theorem fan (d : Graph n t f g h) : Fan.Induced (List.range n) t f g h := by
  refine ⟨⟨List.nodup_range,d.nd,?_,?_,?_,?_⟩,?_⟩
  · intro i a
    simpa using d.vertices _ a
  · intro i a j b q w
    exact (d.induced i a i a j b rfl (.inl q) (.inr w)).1
  · intro i a j b q w
    exact (d.induced i a j b j b w (.inl q) (.inr rfl)).1
  · intro i a j b q w
    exact (d.induced j b i a j b w.symm (.inl rfl) (.inr q)).2
  rintro _ _ _ ⟨⟨i,a,rfl,rfl⟩,⟨j,b,rfl,e⟩,⟨q,m,u,v⟩⟩
  obtain ⟨rfl,rfl⟩ := d.induced i a j b q m e.symm (.inl u.symm) (.inr v.symm)
  exact ⟨_,m,rfl,rfl,rfl⟩

theorem cap (z : Realized n m) : m≤2*Fan.rs n := by
  obtain ⟨X,t,f,g,h,rfl,d⟩ := z
  obtain ⟨_,_,_,_,_,len,r,_⟩ := orient d
  have a := (fan r).bound
  rw [List.length_range] at a
  omega

theorem maxExists (n : Nat) :
    ∃ m, Realized n m ∧ ∀ k, Realized n k → k≤m := by
  have zero : Realized n 0 :=
    ⟨Nat,[],id,id,id,rfl,by constructor <;> simp⟩
  obtain ⟨m,h,_,r⟩ := boundedMax (Realized n) (2*Fan.rs n) ⟨0,zero,cap zero⟩
  exact ⟨m,h,fun k g => r k g (cap g)⟩

noncomputable def M (n : Nat) := (maxExists n).choose

theorem spec (n : Nat) : Realized n (M n) ∧ ∀ k, Realized n k → k≤M n :=
  (maxExists n).choose_spec
end Bridge.Clean.Matching
