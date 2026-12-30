import RowsBound
set_option autoImplicit false
namespace Bridge.Clean.Time
variable {P V : Type} {s : Rows P V} {vs : List V}

abbrev Key (P : Type) := P × P
def has (p : Key P) (a : P) := p.1=a ∨ p.2=a
def apart (p q : Key P) := ∀ a, has p a → ¬ has q a

theorem apart.rev {p q : Key P} (h : apart p q) : apart q p :=
  fun i a b => h i b a

structure Tile (P V : Type) where
  l : Key P
  r : Key P
  x : V

def present (s : Rows P V) (p : Key P) (x : V) :=
  p.1 ≠ p.2 ∧ inc s p.1 x ∧ inc s p.2 x

def valid (s : Rows P V) (t : Tile P V) :=
  present s t.l t.x ∧ present s t.r t.x ∧ apart t.l t.r

structure Family (s : Rows P V) (t : List (Tile P V)) : Prop where
  nd : t.Nodup
  ok : ∀ u ∈ t, valid s u
  sep : ∀ u ∈ t, ∀ v ∈ t, u.x=v.x → u.l=v.l ∨ u.r=v.r → u=v

theorem four (nd : s.Nodup) {x : V} (big : 4 ≤ mass s Prod.snd x) :
    ∃ u, valid s u := by
  let l := select s (fun z => z.2 = x)
  have h : 4 ≤ l.length := big
  have n : l.Nodup := sub.nodup nd
  have ok : ∀ z ∈ l, z ∈ s ∧ z.2 = x := fun _ a => sel.mp a
  match l with
  | [] | [_] | [_,_] | [_,_,_] => simp at h
  | (a,y)::(b,z)::(c,w)::(d,o)::t =>
    obtain ⟨p,e⟩ := ok (a,y) (by simp)
    obtain ⟨q,f⟩ := ok (b,z) (by simp)
    obtain ⟨r,g⟩ := ok (c,w) (by simp)
    obtain ⟨u,j⟩ := ok (d,o) (by simp)
    change y=x at e
    change z=x at f
    change w=x at g
    change o=x at j
    subst y; subst z; subst w; subst o
    simp at n
    refine ⟨⟨(a,b),(c,d),x⟩,⟨n.1.1,p,q⟩,⟨n.2.2.1.1,r,u⟩,?_⟩
    change apart (a,b) (c,d)
    simp only [apart,has]
    grind

theorem pack {s : Rows P V} (nd : s.Nodup) (col : ∀ z ∈ s, z.2 ∈ vs) :
    ∃ t, Family s t ∧ s.length ≤ 4*t.length + 3*vs.length := by
  by_cases large : ∃ x, 4 ≤ mass s Prod.snd x
  · obtain ⟨_,h⟩ := large
    obtain ⟨u,⟨ab,a,b⟩,⟨cd,c,d⟩,distinct⟩ := four nd h
    let used := [(u.l.1,u.x),(u.l.2,u.x),(u.r.1,u.x),(u.r.2,u.x)]
    let done := fun z => z ∈ used
    let rest := select s (fun z => ¬ done z)
    have bound : count s done ≤ used.length :=
      (sub.nodup nd).length_le_of_subset (fun _ h => (sel.mp h).2)
    have pos : 0 < count s done := List.length_pos_of_mem
      (show (u.l.1,u.x) ∈ select s done from sel.mpr ⟨a,by simp [done,used]⟩)
    have add : count s done + rest.length = s.length := part s done
    have small : rest.length < s.length := by omega
    obtain ⟨t,v,h⟩ := pack (s := rest) (sub.nodup nd) (fun z hz => col z (sel.mp hz).1)
    have dis : ∀ w ∈ t, u.x = w.x → ¬ (u.l = w.l ∨ u.r = w.r) := by
      intro w hw eq
      obtain ⟨p,q,_⟩ := v.ok w hw
      rintro (e|e)
      · exact (sel.mp p.2.1).2 (show (w.l.1,w.x) ∈ used by simp [used,e,eq])
      exact (sel.mp q.2.1).2 (show (w.r.1,w.x) ∈ used by simp [used,e,eq])
    refine ⟨u::t,⟨List.nodup_cons.mpr ⟨fun m => dis _ m rfl (.inl rfl),v.nd⟩,?_,?_⟩,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|e
      · subst w; exact ⟨⟨ab,a,b⟩,⟨cd,c,d⟩,distinct⟩
      obtain ⟨⟨p,q,r⟩,⟨j,m,n⟩,z⟩ := v.ok w e
      exact ⟨⟨p,(sel.mp q).1,(sel.mp r).1⟩,⟨j,(sel.mp m).1,(sel.mp n).1⟩,z⟩
    · intro z hz w hw eq e
      rcases List.mem_cons.mp hz with rfl|hzz <;> rcases List.mem_cons.mp hw with rfl|hww
      · rfl
      · exact False.elim (dis _ hww eq e)
      · exact False.elim (dis _ hzz eq.symm (e.imp Eq.symm Eq.symm))
      exact v.sep _ hzz _ hww eq e
    change count s done ≤ 4 at bound
    rw [List.length_cons]; omega
  have h := capacity s Prod.snd vs 3 col (fun x _ =>
    Nat.le_of_not_gt (fun u => large ⟨x,u⟩))
  exact ⟨[],⟨by simp,by simp,by simp⟩,by simp; omega⟩
termination_by s.length
decreasing_by exact small
end Bridge.Clean.Time
