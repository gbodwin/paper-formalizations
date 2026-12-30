import OnlineRows
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}

def Force (vs : List V) (m : Nat) : Nat → List (V × V) → List (V × V) → Prop
  | 0,_,B => m≤B.length
  | p+1,G,B => ∃ F x y, Offer vs G F x y ∧
      ∀ H, Reply F B H x y → Force vs m p F H

theorem contest (u : Force vs m p G B) (v : Win vs k p G B) : m≤k := by
  induction p generalizing G B with
  | zero => exact Nat.le_trans u v
  | succ p ih =>
    obtain ⟨F,x,y,a,b⟩ := u
    obtain ⟨H,h,q⟩ := v _ _ _ a
    exact ih (b _ h) q

theorem march (d : Data E s ps vs) (sep : Separated E A) (a : vs≠[])
    (sorted : rs.Pairwise A) (seen : ∀ r∈rs, SeenBy G E A r)
    (b : B⊆G) (nb : B.Nodup) (ng : G.Nodup) (v : Within G vs)
    (target : m≤B.length+total rs (fun r => mass s Prod.fst r - 1)) :
    Force vs m rs.length G B := by
  induction rs generalizing B G with
  | nil =>
    simp only [empty,Nat.add_zero] at target
    exact target
  | cons r rs ih =>
    obtain ⟨x,l,f,len,step⟩ := sortedRow d a r
    have cl : Clear G (x::l) := fun _ _ k c =>
      sep (step k) (bypass (seen r (.head _)) c)
    have g := (clean cl).mpr ng
    have t : Within (chain x l ++ G) vs :=
      fun e z => (List.mem_append.mp z).elim (inside f e) (v e)
    have o : Offer vs G (chain x l ++ G) x (last x l) :=
      ⟨List.subset_append_right _ _,g,t,f (.head _),f (arrives x l),
        (rowPath x l).grow (List.subset_append_left _ _)⟩
    refine ⟨_,_,_,o,?_⟩
    intro H reply
    obtain ⟨u,j⟩ := reply.done
    have q := compel cl j (List.Subset.trans j.subset reply.legal)
    have nodup : (chain x l ++ B).Nodup := by
      have y := List.nodup_append.mp g
      exact List.nodup_append.mpr ⟨y.1,nb,fun _ i _ z => y.2.2 _ i _ (b z)⟩
    have h := nodup.length_le_of_subset (List.append_subset.mpr ⟨q,reply.keep⟩)
    rw [List.length_append,chainLen] at h
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    apply ih rest _ reply.legal reply.nd g t
    · rw [plus] at target
      omega
    intro r' k e z
    rcases List.mem_append.mp z with c|c
    · exact ⟨r,first r' k,step (points c)⟩
    exact seen r' (.tail _ k) e c

end Bridge.Clean.Distance.Online
