import OnlineMaximum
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

theorem truncate (a : vs≠[]) (v : Within G vs) (nd : G.Nodup)
    (b : B.Nodup) (h : Win vs k p G B) (le : i≤p) : Win vs k i G B := by
  induction i generalizing G B p with
  | zero => exact tailRounds a v nd b h
  | succ i ih =>
    cases p with
    | zero => omega
    | succ p =>
      intro F x y o
      obtain ⟨H,r,w⟩ := h _ _ _ o
      exact ⟨H,r,ih o.inside o.nd r.nd w (by omega)⟩

theorem spine (d : vs.Nodup) (hp : 1≤p) (h : Win vs k p [] []) : vs.length≤k+1 := by
  cases vs with
  | nil => simp
  | cons x l =>
    have a : Clear [] (x::l) := by
      intro y z e p
      obtain ⟨_,j⟩ := p
      cases j with
      | step t _ => contradiction
      | nil =>
        clear h
        generalize x::l=v at e d
        induction v with
        | nil => cases e
        | cons q v ih =>
          rcases e with ⟨rfl,b⟩|m
          · exact (List.nodup_cons.mp d).1 b
          exact ih m (List.nodup_cons.mp d).2
    have win := truncate (by simp) (by simp [Within]) List.nodup_nil List.nodup_nil h hp
    have o : Offer (x::l) [] (chain x l) x (last x l) := by
      refine ⟨by simp,?_,inside (List.Subset.refl _),.head _,arrives _ _,rowPath _ _⟩
      simpa using (clean a).mpr List.nodup_nil
    obtain ⟨H,r,w⟩ := win _ _ _ o
    obtain ⟨u,j⟩ := r.done
    have f := compel a j (by simpa using List.Subset.trans j.subset r.legal)
    have q := o.nd.length_le_of_subset f
    rw [chainLen] at q
    change H.length≤k at w
    simp;omega

end Bridge.Clean.Distance.Online
