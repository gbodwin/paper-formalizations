import DPSigned
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

theorem finiteDP (s : Scale R) (U : Domain R) (n p : Nat) : ∃ k, DP s U n p k := by
  apply leastSize (Uniform s U n p) ((List.range n).length * (List.range n).length)
  intro G D _ h _ v _ _ _
  refine ⟨G,.refl _,fun _ _ _ a => ⟨_,a,(prices _ _).refl _⟩,?_⟩
  apply capacity G Prod.fst _ _ (fun e i => (v e i).1)
  intro y _
  apply cardMap (f:=Prod.snd) (sub.nodup h)
  · intro e a
    exact (v e (sel.mp a).1).2
  intro i a j b eq
  exact Prod.ext ((sel.mp a).2.trans (sel.mp b).2.symm) eq

namespace Negative
theorem descent (k : Nat) : ∃ l, Path net 3 1 l ∧ cost ints price l= -(k:Int) := by
  induction k with
  | zero => exact ⟨[(3,2),(2,1)],.step (by decide) (.step (by decide) (.nil 1)),by decide⟩
  | succ k ih =>
    obtain ⟨l,a,b⟩ := ih
    refine ⟨(3,4)::(4,3)::l,.step (by decide) (.step (by decide) a),?_⟩
    change -1 + (0 + cost ints price l) = _
    omega

theorem unbounded (k : Nat) : ∃ l, Path net 0 1 l ∧ cost ints price l= -(k:Int) := by
  obtain ⟨l,a,b⟩ := descent k
  refine ⟨(0,2)::(2,3)::l,.step (by decide) (.step (by decide) a),?_⟩
  change (0:Int) + (0 + cost ints price l) = _
  omega

theorem undefined : ¬ attained ints price net demand := by
  intro a
  obtain ⟨_,p,_⟩ := unbounded 0
  obtain ⟨m,h⟩ := a (0,1) (by decide) _ p
  obtain ⟨l,q,b⟩ := unbounded ((- cost ints price m).toNat+1)
  have w : cost ints price m ≤ cost ints price l := h.2 _ q
  omega

theorem needsSix (u : Uniform ints (signed Int) 5 1 k) : 6≤k := by
  obtain ⟨H,h,w,le⟩ := u net demand price (by decide) (by decide)
    (by unfold Within;decide) (by unfold Within;decide) rfl trivial
  have eq := whole h w
  subst H
  exact le

theorem fails (o : Bool) :
    ∃ k T, DP ints (signed Int) 5 1 k ∧ Maximum o 5 1 2 T ∧ T < k := by
  obtain ⟨k,h⟩ := finiteDP ints (signed Int) 5 1
  obtain ⟨T,_,g⟩ := maximumExists o 5 1 2 (by decide)
  have le : T≤1*5 := by
    obtain ⟨_,_,_,_,_,_,_,_,d,_,i,j,rfl⟩ := g.1
    simpa only [i,j] using d.area
  have i := needsSix h.1
  exact ⟨k,T,h,g,by omega⟩
end Negative

end Bridge.Clean.Distance
