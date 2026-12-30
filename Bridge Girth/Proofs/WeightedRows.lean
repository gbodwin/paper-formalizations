import WeightedKeys
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}
variable {o : Pair → Pair} {S : Arcs}


/-- For an original query use the cut with a retained first key. -/
theorem start (pos : Positive C G) (a : Assigned C G A o) (h : Independent C G A)
    (S : Arcs) (d : Pair) : ∃ w : Row C G (redirect o S) d, d∈A → w.start=d.1 := by
  have aux := (auxiliary a h S).1
  by_cases i : d∈A
  · obtain ⟨l,p⟩ := h.1 d i
    have req : ∀ e∈G, redirect o S e=d → Required C G d e :=
      fun e j eq => eq ▸ (aux _ j).2
    obtain ⟨x,u,v,L,eq,g,c,k⟩ := cut pos p.1
      (fun e j f => (req e (p.1.1.subset j) f).2)
    refine ⟨⟨x,v,L,c,fun e => ?_⟩,fun _ => ?_⟩
    · rw [k]
      exact ⟨fun ⟨j,b⟩ => ⟨p.1.1.subset j,b⟩,fun ⟨j,b⟩ => ⟨(req _ j b).2 _ p.1,b⟩⟩
    change x=d.1
    subst l
    cases u with
    | nil => cases g; rfl
    | cons e u =>
      have src : e.1=d.1 := by cases g; rfl
      have owner := own a h i p.1 (show e∈e::u++v from .head _)
      have first : First o e := src.trans (congrArg Prod.fst owner.symm)
      have kept : redirect o S e=d := by simp [redirect,first,owner]
      obtain ⟨t,j,key⟩ := (k e).mpr ⟨.head _,kept⟩
      have jv := c.sub j
      rw [key] at jv
      cases g with
      | step _ _ => exact False.elim (p.1.noLater pos _
          (List.mem_append_right u jv) rfl)
  exact ⟨Classical.choice (rows pos aux d),fun j => False.elim (i j)⟩

def SeenTail (d : Pair) (v : Option Arcs) : Prop :=
  ∃ l : Arcs, v=some l ∧ ∃ z∈l, z.1=d.1

theorem decodeBit (pos : Positive C G) (a : Assigned C G A o) (h : Independent C G A)
    (B : ∀ d, Row C G (redirect o S) d) (i : e∈bits G o) :
    e∈S ↔ SeenTail e (some (letters B (o e))) := by
  obtain ⟨j,no⟩ := sel.mp i
  have iff := (auxiliary a h S).2 _ j
  constructor
  · intro m
    obtain ⟨t,k,eq⟩ := ((B (o e)).keys e).mpr ⟨j,iff.mpr (.inr m)⟩
    exact ⟨_,rfl,t.arc,List.mem_map.mpr ⟨_,k,rfl⟩,show t.key.1=e.1 from congrArg Prod.fst eq⟩
  rintro ⟨w,m,z,k,eq⟩
  cases m
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp k
  obtain ⟨g,f⟩ := ((B (o e)).keys _).mp ⟨_,u,rfl⟩
  have req := (auxiliary a h S).1 t.key g
  rw [f] at req
  obtain ⟨l,w⟩ := (a e j).2.1
  have same := tailKey pos w (req.2.2 _ w) ((a e j).2.2 _ w) eq
  rw [same] at f
  exact (iff.mp f).resolve_left no
end Bridge.Clean.Distance.Oracle36
