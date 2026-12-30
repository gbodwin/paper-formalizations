import FiniteReach
set_option autoImplicit false
namespace Bridge.Clean.Network
open Offline Offline.Cut Sampling Dye
open scoped Classical
variable {P V W I : Type} {s : Rows P V} {E : Edge P V} {color : P → I}
    {L : I → Nat → W → Prop} {ps : List P} {vs : List V} {ws : List W}
    {t k b : Nat} {r : P} {x : V} {y : W} {f : W → V → Prop}
open Node
variable {C : List (Link P V W)} {a u : Node P V W}
open Hop Hop.Core Distance Distance.Online
variable {d n J T q m v B l : Nat}

theorem assign (nd : ps.Nodup) (p : 0<d) (u : d≤ps.length) :
    ∃ f : P → Nat, Fits ps (List.range d) (ps.length/d) (ps.length/d+1) f := by
  let c := fun x => ps.idxOf x % d
  obtain ⟨z,_⟩ := List.exists_mem_of_ne_nil ps (List.length_pos_iff.mp (by omega))
  refine ⟨c, fun _ _ => List.mem_range.mpr (Nat.mod_lt _ p),?_⟩
  intro i a
  have hi := List.mem_range.mp a
  let F := select ps (fun x => c x=i)
  let g := fun j => if h : i+j*d<ps.length then ps[i+j*d] else z
  have small : ∀ j∈List.range (ps.length/d), i+j*d<ps.length := by
    intro j b
    have e := Nat.mul_le_mul_right d (List.mem_range.mp b)
    rw [Nat.succ_mul,Nat.mul_comm (ps.length/d)] at e
    have := Nat.mul_div_le ps.length d
    omega
  change ps.length/d≤F.length ∧ F.length≤ps.length/d+1
  constructor
  · rw [← List.length_range (n:=ps.length/d)]
    apply cardMap (f:=g) List.nodup_range
    · intro j b
      simp only [g,dite_eq_left (small j b)]
      exact sel.mpr ⟨List.getElem_mem _,by
        simp only [c,nd.idxOf_getElem,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]⟩
    intro j b k e eq
    simp only [g,dite_eq_left (small j b),dite_eq_left (small k e),nd.getElem_inj] at eq
    exact Nat.eq_of_mul_eq_mul_right p (Nat.add_left_cancel eq)
  rw [← List.length_range (n:=ps.length/d+1)]
  apply cardMap (f:=fun x => ps.idxOf x / d) (sub.nodup nd)
  · intro x h
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt (List.idxOf_lt_length_iff.mpr (sel.mp h).1))))
  intro x h y j e
  have he : ps.idxOf x = ps.idxOf y := by
    have ce : ps.idxOf x % d = ps.idxOf y % d := (sel.mp h).2.trans (sel.mp j).2.symm
    have z := Nat.mod_add_div (ps.idxOf x) d
    rw [ce,e,Nat.mod_add_div] at z
    exact z.symm
  have k := List.idxOf_lt_length_iff.mpr (sel.mp h).1
  have b := List.getElem_idxOf k
  exact b.symm.trans ((nd.getElem_inj.mpr he).trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (sel.mp j).1)))
end Bridge.Clean.Network
