import Induced
set_option autoImplicit false
namespace Bridge.Clean.Fan
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {k : Nat}

def chain (E : Edge P V) (u : Packet V P) := E u.x u.a u.b ∧ E u.x u.b u.c ∧ E u.x u.a u.c

theorem sort (sys : System E (inc s)) {l : Rows V P}
    (fit : ∀ z ∈ l, inc s z.2 z.1) {u : Packet V P} (ok : valid l u) :
    ∃ v, valid l v ∧ chain E v := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := ok
  have x := fit (_,_) a
  have y := fit (_,_) b
  have z := fit (_,_) c
  rcases sys.total x y ab with e|e
  · rcases sys.total y z bc with q|q
    · exact ⟨u,⟨a,b,c,ab,ac,bc⟩,e,q,sys.trans e q⟩
    rcases sys.total x z ac with r|r
    · exact ⟨⟨u.a,u.c,u.b,u.x⟩,⟨a,c,b,ac,ab,bc.symm⟩,r,q,e⟩
    exact ⟨⟨u.c,u.a,u.b,u.x⟩,⟨c,a,b,ac.symm,bc.symm,ab⟩,r,e,q⟩
  rcases sys.total x z ac with q|q
  · exact ⟨⟨u.b,u.a,u.c,u.x⟩,⟨b,a,c,ab.symm,bc,ac⟩,e,q,sys.trans e q⟩
  rcases sys.total y z bc with r|r
  · exact ⟨⟨u.b,u.c,u.a,u.x⟩,⟨b,c,a,bc,ab.symm,ac.symm⟩,r,q,e⟩
  exact ⟨⟨u.c,u.b,u.a,u.x⟩,⟨c,b,a,bc.symm,ac.symm,ab.symm⟩,r,e,q⟩

theorem rowPack {s : Rows V P} {r : Rows P V} (sys : System E (inc r)) (fit : ∀ z ∈ s, inc r z.2 z.1) (nd : s.Nodup) (col : ∀ z ∈ s, z.2 ∈ ps) :
    ∃ t, Pack s t ∧ (∀ u ∈ t, chain E u) ∧ s.length ≤ 3*t.length + 2*ps.length := by
  by_cases large : ∃ x, 3 ≤ mass s Prod.snd x
  · obtain ⟨_,h⟩ := large
    obtain ⟨_,ok⟩ := firstThree nd h
    obtain ⟨u,⟨a,b,c,ab,ac,bc⟩,order⟩ := sort sys fit ok
    let used := [(u.a,u.x),(u.b,u.x),(u.c,u.x)]
    let done := fun z => z ∈ used
    let rest := select s (fun z => ¬ done z)
    have bound : count s done ≤ used.length :=
      (sub.nodup nd).length_le_of_subset (fun _ h => (sel.mp h).2)
    have pos : 0 < count s done :=
      List.length_pos_of_mem (show (u.a,u.x) ∈ select s done from sel.mpr ⟨a,by simp [done,used]⟩)
    have add : count s done + rest.length = s.length := part s done
    have small : rest.length < s.length := by omega
    obtain ⟨t,v,asc,h⟩ := rowPack (s := rest) sys (fun _ m => fit _ (sel.mp m).1) (sub.nodup nd) (fun z hz => col z (sel.mp hz).1)
    have apart : ∀ w ∈ t, u.x = w.x → ¬ (u.a = w.a ∨ u.b = w.b ∨ u.c = w.c) := by
      intro w hw eq
      obtain ⟨p,q,r,_⟩ := v.ok w hw
      rintro (e|e|e)
      · exact (sel.mp p).2 (show (w.a,w.x) ∈ used by simp [used,e,eq])
      · exact (sel.mp q).2 (show (w.b,w.x) ∈ used by simp [used,e,eq])
      exact (sel.mp r).2 (show (w.c,w.x) ∈ used by simp [used,e,eq])
    refine ⟨u::t,⟨List.nodup_cons.mpr ⟨fun m => apart _ m rfl (.inl rfl),v.nd⟩,?_,?_⟩,?_,?_⟩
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
    · intro i m
      rcases List.mem_cons.mp m with rfl|a
      · exact order
      exact asc _ a
    change count s done ≤ 3 at bound
    rw [List.length_cons]; omega
  have h := capacity s Prod.snd ps 2 col (fun x _ =>
    Nat.le_of_not_gt (fun u => large ⟨x,u⟩))
  exact ⟨[],⟨by simp,by simp,by simp⟩,by simp,by simp; omega⟩
termination_by s.length
decreasing_by exact small
end Bridge.Clean.Fan
