import Painting
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {P V : Type} {s : Rows P V} {vs : List V}

structure Packet (P V : Type) where
  a : P
  b : P
  c : P
  x : V

def valid (s : Rows P V) (u : Packet P V) :=
  inc s u.a u.x ∧ inc s u.b u.x ∧ inc s u.c u.x ∧
  u.a ≠ u.b ∧ u.a ≠ u.c ∧ u.b ≠ u.c

structure Pack (s : Rows P V) (t : List (Packet P V)) : Prop where
  nd : t.Nodup
  ok : ∀ u ∈ t, valid s u
  sep : ∀ u ∈ t, ∀ w ∈ t, u.x = w.x →
    u.a = w.a ∨ u.b = w.b ∨ u.c = w.c → u = w

theorem firstThree (nd : s.Nodup) {x : V} (big : 3 ≤ mass s Prod.snd x) :
    ∃ u, valid s u := by
  let l := select s (fun z => z.2 = x)
  have h : 3 ≤ l.length := big
  have n : l.Nodup := sub.nodup nd
  have ok : ∀ z ∈ l, z ∈ s ∧ z.2 = x := fun _ a => sel.mp a
  match l with
  | [] | [_] | [_,_] => simp at h
  | (a,y)::(b,z)::(c,w)::t =>
    obtain ⟨p,e⟩ := ok (a,y) (by simp)
    obtain ⟨q,f⟩ := ok (b,z) (by simp)
    obtain ⟨r,g⟩ := ok (c,w) (by simp)
    change y = x at e
    change z = x at f
    change w = x at g
    subst y; subst z; subst w
    simp at n
    exact ⟨⟨a,b,c,x⟩,p,q,r,n.1.1,n.1.2.1,n.2.1.1⟩

theorem pack {s : Rows P V} (nd : s.Nodup) (col : ∀ z ∈ s, z.2 ∈ vs) :
    ∃ t, Pack s t ∧ s.length ≤ 3*t.length + 2*vs.length := by
  by_cases large : ∃ x, 3 ≤ mass s Prod.snd x
  · obtain ⟨_,h⟩ := large
    obtain ⟨u,a,b,c,ab,ac,bc⟩ := firstThree nd h
    let used := [(u.a,u.x),(u.b,u.x),(u.c,u.x)]
    let done := fun z => z ∈ used
    let rest := select s (fun z => ¬ done z)
    have bound : count s done ≤ used.length :=
      (sub.nodup nd).length_le_of_subset (fun _ h => (sel.mp h).2)
    have pos : 0 < count s done :=
      List.length_pos_of_mem (show (u.a,u.x) ∈ select s done from sel.mpr ⟨a,by simp [done,used]⟩)
    have add : count s done + rest.length = s.length := part s done
    have small : rest.length < s.length := by omega
    obtain ⟨t,v,h⟩ := pack (s := rest) (sub.nodup nd) (fun z hz => col z (sel.mp hz).1)
    have apart : ∀ w ∈ t, u.x = w.x → ¬ (u.a = w.a ∨ u.b = w.b ∨ u.c = w.c) := by
      intro w hw eq
      obtain ⟨p,q,r,_⟩ := v.ok w hw
      rintro (e|e|e)
      · exact (sel.mp p).2 (show (w.a,w.x) ∈ used by simp [used,e,eq])
      · exact (sel.mp q).2 (show (w.b,w.x) ∈ used by simp [used,e,eq])
      exact (sel.mp r).2 (show (w.c,w.x) ∈ used by simp [used,e,eq])
    refine ⟨u::t,⟨List.nodup_cons.mpr ⟨fun m => apart _ m rfl (.inl rfl),v.nd⟩,?_,?_⟩,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with e|e
      · subst w; exact ⟨a,b,c,ab,ac,bc⟩
      obtain ⟨p,q,r,j⟩ := v.ok w e
      exact ⟨(sel.mp p).1,(sel.mp q).1,(sel.mp r).1,j⟩
    · intro z hz w hw eq e
      rcases List.mem_cons.mp hz with rfl|hzz <;> rcases List.mem_cons.mp hw with rfl|hww
      · rfl
      · exact False.elim (apart _ hww eq e)
      · exact False.elim (apart _ hzz eq.symm (e.imp Eq.symm (fun z => z.imp Eq.symm Eq.symm)))
      exact v.sep _ hzz _ hww eq e
    change count s done ≤ 3 at bound
    rw [List.length_cons]; omega
  have h := capacity s Prod.snd vs 2 col (fun x _ =>
    Nat.le_of_not_gt (fun u => large ⟨x,u⟩))
  exact ⟨[],⟨by simp,by simp,by simp⟩,by simp; omega⟩
termination_by s.length
decreasing_by exact small
end Bridge.Clean.Fan
