import PortChain
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

theorem components {d : ℕ} (h : d ≤ K) (u : (layout F π).Vert W) (j : Site F) (w : W)
    (f : (nextBox F π B hl).cells.tag d u = Nat.pair (num j) (B.cells.tag d w)) :
    (layout F π).idx u=j ∧ B.cells.tag d ((layout F π).loc u)=B.cells.tag d w := by
  change (if d ≤ K then Nat.pair (num ((layout F π).idx u)) (B.cells.tag d ((layout F π).loc u))
    else 0) = _ at f
  rw [ite_eq_left h,Nat.pair_eq_pair] at f
  exact ⟨inj f.1,f.2⟩

theorem pullback {d : ℕ} (h : d < K) (x : W) (j : Site F)
    (u v : (layout F π).Vert W) (e : (nextBox F π B hl).graph.edge u v)
    (a : (nextBox F π B hl).cells.tag (d+1) u = Nat.pair (num j) (B.cells.tag (d+1) x))
    (b : (nextBox F π B hl).cells.tag (d+1) v = Nat.pair (num j) (B.cells.tag (d+1) x)) :
    ∃ m n, B.graph.edge m n ∧ B.cells.tag (d+1) m = B.cells.tag (d+1) x ∧
      B.cells.tag (d+1) n = B.cells.tag (d+1) x ∧
      (nextBox F π B hl).cells.tag d u = Nat.pair (num j) (B.cells.tag d (turn (side j.1.val) m n)) ∧
      (nextBox F π B hl).cells.tag d v = Nat.pair (num j) (B.cells.tag d (turn (side j.1.val) n m)) ∧
      B.graph.level n-B.graph.level m ≤
        (nextBox F π B hl).graph.level v-(nextBox F π B hl).graph.level u := by
  obtain ⟨ua,uc⟩ := components F hl π h u j x a
  obtain ⟨vb,vc⟩ := components F hl π h v j x b
  cases e with
  | @normal i m n g s w =>
    change i=j at ua
    clear vb;subst j
    rw [(layout F π).put_in g] at uc vc
    change side i.1.val=true at s
    refine ⟨m,n,w,uc,vc,?_,?_,?_⟩
    · rw [s];exact tagInner F hl π h g _
    · rw [s];exact tagInner F hl π h g _
    change _ ≤ (layout F π).level B _ _ - (layout F π).level B _ _
    change side ((layout F π).row i)=true at s
    simp only [Layout.level,idx,put,loc,ite_eq_left g,s,ite_true];omega
  | @reversed i m n g s w =>
    change i=j at ua
    clear vb;subst j
    rw [(layout F π).put_in g] at uc vc
    change side i.1.val=false at s
    refine ⟨n,m,w,vc,uc,?_,?_,?_⟩
    · rw [s];exact tagInner F hl π h g _
    · rw [s];exact tagInner F hl π h g _
    change _ ≤ (layout F π).level B _ _ - (layout F π).level B _ _
    change side ((layout F π).row i)=false at s
    have := B.bound m
    have := B.bound n
    simp only [Layout.level,idx,put,loc,ite_eq_left g,s,Bool.false_eq_true,ite_false];omega
  | @seam i k c w =>
    change i=j at ua
    change k=j at vb
    have g := (layout F π).next i k c w
    rw [ua,vb] at g;omega

def copy (q : Next F Q) {i : ℕ} (u : 0 < i) (v : i < 2*l) :
    Copy R.table q.2 (table R F hl π) q (side i) :=
  let j := walk F π R.ask q i
  have p : (layout F π).row j=i := walkRow F π R.ask q v.le
  have g : (layout F π).inner j := by rw [inner,p];exact ⟨u,v⟩
  { put := (layout F π).put j
    key := Nat.pair (num j)
    unpack := fun a => a.unpair.2
    back := fun a => by simp
    tag := fun d h w => by
      change (if d ≤ K then Nat.pair _ (B.cells.tag d ((layout F π).loc ((layout F π).put j w)))
        else 0) = _
      rw [ite_eq_left h,(layout F π).put_in g];rfl
    marked := fun d h a e => by
      change hits R F π q d _
      rw [hits,ite_eq_left h]
      exact ⟨i,u,v,a,e,rfl⟩
    edge := fun a b e => by
      cases s : side i
      · exact Layout.Edge.reversed g ((congrArg side p).trans s) e
      exact Layout.Edge.normal g ((congrArg side p).trans s) e
    pull := fun d h x a b e t z => by
      have w := pullback F hl π h x j a b e t z
      change j.1.val=i at p
      rw [p] at w
      exact w }
end Ports
end
