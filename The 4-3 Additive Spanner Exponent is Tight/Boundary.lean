import Additive.Deletion
import Additive.Gap
import Additive.Box
/-! Finite boundary example. Two distinct base arcs have a common head.
The spare port yields a two-step detour after deleting the tagged turns. -/
namespace Boundary
open AdditiveLB AdditiveLB.Box SimpleGraph
abbrev V := Point 1 1 2
abbrev P := Pair 1 1 2
def B := build 1 1 2 (by decide)
def p : P := (fun _ ↦ 0,fun _ ↦ 1,0)
def q : P := (fun _ ↦ 1,fun _ ↦ 0,1)
def r := (p,p)
def M : Set (P × P) := {w | w ≠ r}
def a := X B r ⟨0,by decide⟩
def b := Y B r ⟨0,by decide⟩
def spare := X B (q,p) ⟨0,by decide⟩

theorem meet : B.pos p 1 = B.pos q 1 := by
  apply Prod.ext
  · funext i
    rfl
  · decide

theorem upper :
    (graph B M).edist (left a) (right b) ≤ ↑(16 : ℕ) := by
  have join : dest B a = dest B spare := by
    change (true,B.pos p 1,B.pos p 0) = (true,B.pos q 1,B.pos p 0)
    rw [meet]
  have available : tag spare b ∈ M := by
    intro e
    have h := congrArg (fun t : P × P ↦ (t.1.1 0).val) e
    exact absurd (show (1 : ℕ) = 0 from h) (by decide)
  have t := short_link B M (Link.finish a spare join)
  have u := short_link B M (Link.turn spare b (join.symm.trans rfl) available)
  exact concat (concat (concat (segment B M a) t) u) (segment B M b)

theorem exact_gap :
    (graph B M).edist (src B r (by decide)) (tgt B r (by decide)) =
      ↑(cost 1 + (2*1-1)) := by
  exact le_antisymm upper (expensive B r M (by decide) (fun h ↦ h rfl))
#print axioms exact_gap
end Boundary

namespace Boundary
open AdditiveLB SimpleGraph

def single := (graph B Set.univ).deleteEdges {s(right a,left b)}

theorem missing : ¬ (graph B M).Adj (right a) (left b) := by
  intro h
  have t : (graph B M).edist (right a) (left b) ≤ ↑(1 : ℕ) := by
    rw [edist_eq_one_iff_adj.mpr h,Nat.cast_one]
  have l := concat (concat (segment B M a) t) (segment B M b)
  have lo : ↑(16 : ℕ) ≤ (graph B M).edist (left a) (right b) := exact_gap.ge
  have bad : (16 : ℕ) ≤ 15 := ENat.natCast_le_natCast.mp (lo.trans l)
  exact absurd bad (by decide)

theorem retains : graph B M ≤ single := by
  have lift {x y} (l : Link B M x y) : Link B Set.univ x y := by
    cases l with
    | step _ _ h t => exact .step _ _ h t
    | start _ _ h => exact .start _ _ h
    | finish _ _ h => exact .finish _ _ h
    | turn u v h _ => exact .turn u v h (Set.mem_univ _)
  intro x y h
  apply deleteEdges_adj.mpr
  refine ⟨⟨h.1,h.2.imp lift lift⟩,?_⟩
  intro e
  change s(x,y) = s(right a,left b) at e
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact missing h
  · exact missing h.symm

/-- Even deleting just the designated turn cannot force strict inequality. -/
theorem strict_fails :
    ¬ (↑(cost 1 + (2*1-1)) < single.edist (left a) (right b)) :=
  not_lt.mpr ((edist_anti retains).trans upper)
#print axioms strict_fails
end Boundary

namespace Boundary
open AdditiveLB AdditiveLB.Exact SimpleGraph

theorem only_turn : removed B {r} = {s(right a,left b)} := by
  ext e
  constructor
  · rintro ⟨w,hw,c,d,i,u,v,h⟩
    change w = r at hw
    subst w
    have t : i = 0 := by have := v.1; omega
    subst i
    have ec : c = a := arc_id B (by unfold code; rw [u.2.1,u.2.2]; rfl)
    have ed : d = b := arc_id B (by unfold code; rw [v.2.1,v.2.2]; rfl)
    subst c
    subst d
    exact h
  · intro h
    exact ⟨r,rfl,a,b,0,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,rfl⟩,h⟩

theorem exact_single :
    (paper B {r}).edist (left a) (right b) = ↑(16 : ℕ) := by
  refine le_antisymm ?_ (claim_seven B r {r} (by decide) rfl)
  rw [paper,only_turn]
  exact (edist_anti retains).trans upper

theorem before_deletion :
    (paper B ∅).edist (left a) (right b) = ↑(15 : ℕ) :=
  claim_six B r ∅ (by decide) (Set.notMem_empty _)

#print axioms exact_single
#print axioms before_deletion
end Boundary
