import PortEmbedding
set_option autoImplicit false
open Hierarchy.Hop Hierarchy.Hop.Weighted
open scoped Classical
noncomputable section
namespace Ports
variable {W V Q U : Type} {K M l d N T : ℕ} {G : Weighted W} {J : Weighted V}
  {A : G.Cells K} {C : J.Cells M} {P : A.Queries l Q} {D : C.Queries l U}
  {q : Q} {r : U} {x y : W} {s : Bool}

namespace Copy
variable (R : Rail P q d N T x y) (g : Bounded R) (h : d<K)
include h in
def straight (E : Copy P q D r true) : Rail D r d N T (E.put x) (E.put y) where
  entry i := E.put (R.entry i)
  exit i := E.put (R.exit i)
  phase a := R.phase (E.unpack a)
  first := congrArg E.put R.first
  last := congrArg E.put R.last
  same i z := by rw [E.tag d h.le,E.tag d h.le,R.same i z]
  index i z := by rw [E.tag d h.le,E.back,R.index i z]
  visited i z := by rw [E.tag d h.le]; exact E.marked d h _ (R.visited i z)
  cross i z := E.edge _ _ (R.cross i z)
  localPath i z := E.orient (R.localPath i z)
  weight u v e a b n := by
    rw [E.tag _ h] at a b
    obtain ⟨i,j,f,o,p,t,m,k⟩ := E.pull d h x u v e a b
    rw [t,m] at n
    have w := R.weight i j f o p (mt (congrArg E.key) n)
    rw [t,m,E.back,E.back]
    exact ⟨w.1,w.2.trans k⟩
  rigid a i j := by
    rw [E.tag _ h,E.tag d h.le] at i j
    obtain ⟨b,p⟩ := E.project h i
    have w := (E.project h j).2
    simp only [turn,ite_true,E.back] at p w
    obtain ⟨v,t⟩ := R.rigid _ p w
    rw [E.tag d h.le]
    exact ⟨v,(b (by rw [E.back])).trans (congrArg E.key t)⟩

include h g in
def reverse (E : Copy P q D r false) : Rail D r d N T (E.put y) (E.put x) where
  entry i := E.put (R.exit (N-i))
  exit i := E.put (R.entry (N-i))
  phase a := N-R.phase (E.unpack a)
  first := by rw [Nat.sub_zero,R.last]
  last := by rw [Nat.sub_self,R.first]
  same i z := by rw [E.tag d h.le,E.tag d h.le,R.same _ (Nat.sub_le _ _)]
  index i z := by
    rw [E.tag d h.le,E.back,R.same _ (Nat.sub_le _ _),R.index _ (Nat.sub_le _ _)]
    omega
  visited i z := by
    rw [E.tag d h.le,R.same _ (Nat.sub_le _ _)]
    exact E.marked d h _ (R.visited _ (Nat.sub_le _ _))
  cross i z := by
    rw [show N-i=N-(i+1)+1 by omega]
    exact E.edge _ _ (R.cross _ (by omega))
  localPath i _ := E.orient (R.localPath _ (Nat.sub_le _ _))
  weight u v e a b n := by
    rw [E.tag _ h,g.2] at a b
    obtain ⟨i,j,f,o,p,t,m,k⟩ := E.pull d h x u v e a b
    rw [t,m] at n
    have w := R.weight i j f o p (mt (congrArg E.key) (Ne.symm n))
    rw [t,m,E.back,E.back]
    have := g.1 (A.tag d j)
    refine ⟨?_,w.2.trans k⟩
    change N-R.phase (A.tag d i)=N-R.phase (A.tag d j)+1
    omega
  rigid a i j := by
    rw [E.tag _ h,g.2,E.tag d h.le] at i j
    obtain ⟨b,p⟩ := E.project h i
    have w := (E.project h j).2
    simp only [turn,Bool.false_eq_true,ite_false,E.back] at p w
    obtain ⟨v,t⟩ := R.rigid _ w p
    rw [E.tag d h.le,Nat.sub_sub_self v,R.same _ v]
    exact ⟨Nat.sub_le _ _,(b (by rw [E.back])).trans (congrArg E.key t)⟩
end Copy
end Ports
end
