prelude
import Uniform49
namespace Blocks49
open JointCover LocalGraph Select49 Event38 Duo47 Corrected Branch38
variable {r x N m A : Nat}

def ids := [false,true]
def sets (N m : Nat) (i : Bool) := (vs N).filter fun z => color m z == i
def family (N m x : Nat) := chosen ids (sets N m) (x^10) N.log2

theorem padded : Padded (left N m) ids (sets N m) 1 := by
  refine ⟨by simp [ids],fun i _ => (nd _).filter _,?_,?_⟩
  · intro z
    cases e : color m z <;> simp [ids,sets,e]
  · intro x
    refine ⟨color m x,by cases color m x <;> simp [ids],by simp [sets],?_⟩
    intro z h
    simp [sets,(adj.mp h).1]

theorem short (I : List Bool) : Short (left N m) (sets N m) I 12 := by
  intro i _ a ha b hb
  by_cases e : a=b
  · subst b;exact Host.stay _ _ _ _
  have eq : color m a = color m b := by
    simp [sets] at ha hb
    exact ha.trans hb.symm
  rcases adj.mpr ⟨eq,e⟩ with t|t
  · exact ⟨[(a,b)],.step _,by simp,by simpa⟩
  · exact ⟨[(b,a)],.flip (.step (b,a)),by simp,by simpa⟩

theorem split : Host.Split (whole N) (cut N m) (left N m) := by
  intro e
  rw [←exactCut,List.mem_append,avoid_iff]
  constructor
  · intro h
    by_cases a : e ∈ cut N m
    · exact .inl a
    · exact .inr ⟨h,a⟩
  · exact fun h => h.elim (fun a => (List.mem_filter.mp a).1) And.left

theorem together (s : Gap48.Scale r x N) (eq : m=x^10/(8*r))
    {sol : Solvers (order (sets N m)) (Fin N) (E N)}
    (ok : Contract id (vert (sets N m)) (left N m) (family N m x) Gap48.H
      (Select49.fee N (x^10) N.log2 Gap48.H) 1 (floorLoad (x^10) N.log2) N A sol) :
    let U := floorLoad (x^10) N.log2
    let I := family N m x
    let draws := run id (vert (sets N m)) (left N m) I Gap48.H
      (Select49.fee N (x^10) N.log2 Gap48.H) 1 (bits N)
      U (fun _ => U) (fun i => 6*order (sets N m) i) sol
    risk (draws.map fun H => unite (whole N) (cut N m) (I.flatMap H))
      (fun Y => Rounding.result id (whole N) Y 1 ((1440*Gap48.H)^162)
        ((cut N m).length + N*(1*U)*Gap48.H)) (loss I.length A) (N^5) := by
  obtain ⟨p,l,_,g,_⟩ := parameters s
  change 4≤x^10/(8*r) at p
  rw [←eq] at p
  subst m
  obtain ⟨e,a,_⟩ := active (by omega : 2≤x^10/(8*r)) (show x^10/(8*r) ≤ N by omega)
  have room : 1 ≤ 20*x^4 := Nat.mul_pos (by decide) (Nat.pow_pos s.pos)
  exact uniform s padded (expands l (by omega) (by decide) g)
    (fun _ he => (adj.mp (.inl he)).2) (short _) (simple _) (List.length_pos_of_mem a)
    (by decide) room (simple _) split ok
end Blocks49
