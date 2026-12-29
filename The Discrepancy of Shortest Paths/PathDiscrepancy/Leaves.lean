import PathDiscrepancy.Deletion
import PathDiscrepancy.GridConnect

/-! One pendant terminal per vertex. Keeping every terminal preserves
the indexing of all ordered pairs when a hard restriction is taken. -/
namespace PathDiscrepancy.Leaves
open Finset Ordered Shortcuts
variable {V R : Type*}

def core (x : V) := (x,false)
def tip (x : V) := (x,true)
def link (a : V → V → Prop) (x y : V × Bool) :=
  if x.2 then y = core x.1 else if y.2 then x = core y.1 else a x.1 y.1

def tariff [One R] (w : V → V → R) (x y : V × Bool) :=
  if x.2 || y.2 then 1 else w x.1 y.1

variable {a : V → V → Prop} {x y : V} {p : List V}

theorem symmetric (sym : ∀ i j, a i j → a j i) (u v : V × Bool) :
    link a u v → link a v u := by
  rcases u with ⟨u,_|_⟩ <;> rcases v with ⟨v,_|_⟩ <;> simp [link,core]
  exact sym u v

theorem push (h : route a x y p) : route (link a) (core x) (core y) (p.map core) := by
  refine ⟨by rw [List.head?_map,h.1]; rfl,by rw [List.getLast?_map,h.2.1]; rfl,?_⟩
  exact (List.isChain_map _).mpr (h.2.2.imp (fun {_ _} e => e))

theorem only_core {q : List (V × Bool)} (h : route (link a) (core x) (core y) q)
    (nd : q.Nodup) : ∃ p, route a x y p ∧ p.map core = q := by
  induction q using List.twoStepInduction generalizing x with
  | nil => simp [route] at h
  | singleton u =>
    have e : u = core x := Option.some.inj h.1
    have f : x = y := congrArg Prod.fst (e.symm.trans (Option.some.inj h.2.1))
    subst y
    exact ⟨[x],⟨rfl,rfl,.singleton _⟩,by simp [e]⟩
  | cons_cons u v t _ ih =>
    have e : u = core x := Option.some.inj h.1
    subst u
    obtain ⟨edge,ch⟩ := List.isChain_cons_cons.mp h.2.2
    have last := h.2.1
    rw [List.getLast?_cons_cons] at last
    rcases v with ⟨v,_|_⟩
    · obtain ⟨p,hp,eq⟩ := ih (core v) (x := v) ⟨rfl,last,ch⟩ nd.tail
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hp.1
      exact ⟨x::v::r,⟨rfl,by rw [List.getLast?_cons_cons]; exact hp.2.1,
        List.isChain_cons_cons.mpr ⟨edge,hp.2.2⟩⟩,by rw [List.map_cons,eq]; rfl⟩
    cases t with
    | nil => simp [core] at last
    | cons w t =>
      have ew : w = core x := (show w = core v from (List.isChain_cons_cons.mp ch).1).trans
        (show core x = core v from edge).symm
      exact ((List.nodup_cons.mp nd).1 (by simp [ew])).elim

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {w : V → V → R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem charge (w : V → V → R) (p : List V) :
    cost (tariff w) (p.map core) = cost w p := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton => simp [cost]
  | cons_cons u v t _ ih =>
    change w u v + cost (tariff w) ((v::t).map core) = w u v + cost w (v::t)
    rw [ih v]

omit [IsStrictOrderedRing R] in
theorem protect (h : uniqueSimple a w x y p) :
    uniqueSimple (link a) (tariff w) (core x) (core y) (p.map core) := by
  refine ⟨push h.1,h.2.1.map (fun _ _ e => congrArg Prod.fst e),?_⟩
  intro q hq nd ne
  obtain ⟨r,hr,rfl⟩ := only_core hq nd
  rw [charge,charge]
  exact h.2.2 _ hr (List.Nodup.of_map _ nd) (fun e => ne (congrArg (List.map core) e))

end PathDiscrepancy.Leaves
