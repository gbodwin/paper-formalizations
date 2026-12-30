import IndSpine
import GapMoment
set_option autoImplicit false
namespace Bridge.Clean.Distance.Link
open scoped Classical
open Hop
variable {P V R : Type} {s : Scale R} {G : Graph V} {vs : List V} {x y z : V}
  {b : R} {i j m k n p h c d T : Nat} {U : List (V × V)} {J : Arcs}

def coins (s : Scale R) (b : R) : Nat → R
| 0 => s.zero
| m+1 => s.add b (coins s b m)

theorem add (s : Scale R) (b : R) (i j : Nat) :
    s.add (coins s b i) (coins s b j)=coins s b (i+j) := by
  induction i with
  | zero => simp [coins,s.left]
  | succ i ih => rw [Nat.succ_add,coins,s.assoc,ih,coins]

theorem reflect (u : DenseScale s) (g : ¬s.le b s.zero)
    (le : s.le (coins s b i) (coins s b j)) : i≤j := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have f : ∀ m, s.le s.zero (coins s b m) := by
        intro m
        induction m with
        | zero => exact s.refl _
        | succ m ih =>
          have a := (s.postAdd (coins s b m) _ _).mpr ((s.total _ _).resolve_right g)
          rw [s.left] at a
          exact s.trans ih a
      have t := (s.preAdd b _ _).mpr (f i)
      rw [u.comm b s.zero,s.left] at t
      exact False.elim (g (s.trans t le))
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_le_succ (ih ((s.preAdd b _ _).mp le))

structure Naming (vs : List V) where
  name : V → Nat
  read : Nat → V
  fit : ∀ x∈vs, name x < vs.length
  undo : ∀ x∈vs, read (name x)=x

theorem naming (a : 0<vs.length) : Nonempty (Naming vs) := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil vs (by intro eq;rw [eq] at a;contradiction)
  refine ⟨⟨fun y => vs.idxOf y,fun i => vs.getD i x,
    fun _ i => List.idxOf_lt_length_iff.mpr i,?_⟩⟩
  intro y i
  have t := List.idxOf_lt_length_iff.mpr i
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem t,List.getElem_idxOf t];rfl

def pair {X Y : Type} (f : X → Y) (e : X × X) := (f e.1,f e.2)

variable {N : Naming vs}
theorem Naming.back (N : Naming vs) (e : V × V) (i : e.1∈vs) (j : e.2∈vs) :
    pair N.read (pair N.name e)=e := by simp [pair,N.undo _ i,N.undo _ j]

theorem Naming.data (N : Naming vs) (a : Within U vs) (g : U.Nodup) :
    (U.map (pair N.name)).Nodup ∧ Within (U.map (pair N.name)) (List.range vs.length) := by
  refine ⟨mapDistinct g ?_,?_⟩
  · intro e i q j eq
    exact (N.back e (a e i).1 (a e i).2).symm.trans ((congrArg _ eq).trans
      (N.back q (a q j).1 (a q j).2))
  intro e i
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
  exact ⟨List.mem_range.mpr (N.fit _ (a q j).1),List.mem_range.mpr (N.fit _ (a q j).2)⟩

end Bridge.Clean.Distance.Link
