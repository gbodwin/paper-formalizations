import Lift43
set_option autoImplicit false
open Detour43
namespace Hierarchy.Hop.Weighted
variable {V : Type} {G : Weighted V} {K : ℕ} {x y z w : V} {d : ℕ}

def Adjacent (G : Weighted V) (x y : V) := G.edge x y ∨ G.edge y x

/-- Local data of a layered vertex substitution. Cell names are disjoint
across different copies. At each sibling interface the attaching vertex
is a function of the ordered pair of cells. On a replaced vertex the
different incident interfaces use distinct ports, which themselves are
outside the next round of substitutions. -/
structure Cells (G : Weighted V) (K : ℕ) where
  tag : ℕ → V → ℕ
  above : ℕ → ℕ → ℕ
  layer : ℕ → ℕ → ℕ
  attach : ℕ → ℕ → ℕ → V
  atom : Function.Injective (tag 0)
  root : ∀ x y, tag K x = tag K y
  parent : ∀ d x, above d (tag d x) = tag (d+1) x
  layered : ∀ d x y, G.Adjacent x y → tag d x ≠ tag d y → tag (d+1) x = tag (d+1) y →
    Adj (layer d (tag d x)) (layer d (tag d y))
  endpoint : ∀ d x y, G.Adjacent x y → tag d x ≠ tag d y → tag (d+1) x = tag (d+1) y →
    attach d (tag d x) (tag d y) = x
  portAtom : ∀ d x y, G.Adjacent x y → tag (d+1) x ≠ tag (d+1) y →
    tag (d+2) x = tag (d+2) y → ∀ z, tag d x = tag d z → x = z
  distinct : ∀ d x y z, G.Adjacent x y → G.Adjacent x z →
    tag d x ≠ tag d y → tag d x ≠ tag d z →
    tag (d+1) x = tag (d+1) y → tag (d+1) x = tag (d+1) z →
    (∃ u, tag d x = tag d u ∧ x ≠ u) → tag d y = tag d z

namespace Cells
variable (A : Cells G K)
def Link (d a b : ℕ) :=
  a ≠ b ∧ ∃ x y, G.Adjacent x y ∧ A.tag d x = a ∧ A.tag d y = b

theorem up (h : A.tag d x = A.tag d y) : A.tag (d+1) x = A.tag (d+1) y := by
  rw [← A.parent,← A.parent,h]

theorem top (h : K ≤ d) : A.tag d x = A.tag d y := by
  induction d, h using Nat.le_induction with
  | base => exact A.root x y
  | succ _ _ ih => exact A.up ih

theorem bridge {d : ℕ} (p : G.Adjacent x y) (q : G.Adjacent z w)
    (h : A.tag d x ≠ A.tag d y) (u : A.tag d x = A.tag d z) (v : A.tag d y = A.tag d w) :
    x = z := by
  by_cases s : A.tag (d+1) x = A.tag (d+1) y
  · have t : A.tag (d+1) z = A.tag (d+1) w := (A.up u).symm.trans (s.trans (A.up v))
    have b : A.tag d z ≠ A.tag d w := by rw [← u,← v];exact h
    exact (A.endpoint d x y p h s).symm.trans (by rw [u,v]; exact A.endpoint d z w q b t)
  have lo : d+1 < K := lt_of_not_ge (fun g => s (A.top g))
  exact bridge p q s (A.up u) (A.up v)
termination_by K-d

theorem symm {a b : ℕ} (p : A.Link d a b) : A.Link d b a := by
  obtain ⟨h,x,y,g,u,v⟩ := p
  exact ⟨Ne.symm h,y,x,Or.symm g,v,u⟩

theorem lift {a b : ℕ} (p : A.Link d a b) (h : A.above d a ≠ A.above d b) :
    A.Link (d+1) (A.above d a) (A.above d b) := by
  obtain ⟨_,x,y,g,rfl,rfl⟩ := p
  exact ⟨h,x,y,g,(A.parent d x).symm,(A.parent d y).symm⟩

theorem localStep {a b : ℕ} (p : A.Link d a b) (h : A.above d a = A.above d b) :
    Adj (A.layer d a) (A.layer d b) := by
  obtain ⟨n,x,y,g,rfl,rfl⟩ := p
  rw [A.parent,A.parent] at h
  exact A.layered d x y g n h

theorem collision {a b c : ℕ} (p : A.Link d a b) (q : A.Link d a c)
    (u : A.above d a ≠ A.above d b) (v : A.above d b = A.above d c) : b = c := by
  obtain ⟨_,i,j,h,rfl,rfl⟩ := p
  obtain ⟨_,k,l,g,w,rfl⟩ := q
  rw [A.parent,A.parent] at u v
  exact congrArg (A.tag d) (A.bridge (Or.symm h) (Or.symm g) (Ne.symm u) v (A.up w.symm))

theorem triangle (d a b c : ℕ) (p : A.Link d a b) (q : A.Link d a c) (r : A.Link d b c) :
    False := by
  by_cases u : A.above d a = A.above d b
  · by_cases v : A.above d a = A.above d c
    · have f := A.localStep p u
      have g := A.localStep q v
      have h := A.localStep r (u.symm.trans v)
      unfold Adj at *
      omega
    exact p.1 (A.collision (A.symm q) (A.symm r) (Ne.symm v) u)
  by_cases v : A.above d a = A.above d c
  · exact q.1 (A.collision (A.symm p) r (Ne.symm u) v)
  by_cases w : A.above d b = A.above d c
  · exact r.1 (A.collision p q u w)
  have lo : d+1 < K := by
    obtain ⟨_,i,j,_,hi,hj⟩ := p
    rw [← hi,← hj,A.parent,A.parent] at u
    exact lt_of_not_ge (fun g => u (A.top g))
  exact triangle _ _ _ _ (A.lift p u) (A.lift q v) (A.lift r w)
termination_by K-d

theorem exposed {d : ℕ} (p : G.Adjacent x w) (e : A.tag (d+1) x ≠ A.tag (d+1) w)
    (u : A.tag d x = A.tag d y) : x = y := by
  by_cases t : A.tag (d+2) x = A.tag (d+2) w
  · exact A.portAtom d x w p e t y u
  have lo : d+2 < K := lt_of_not_ge (fun g => t (A.top g))
  exact exposed p t (A.up u)
termination_by K-d

theorem turn (p : G.Adjacent x w) (q : G.Adjacent x z)
    (h : w ≠ z) (g : x ≠ y)
    (e : A.tag (d+1) x ≠ A.tag (d+1) w) (t : A.tag (d+1) x = A.tag (d+1) y) :
    A.tag (d+1) x = A.tag (d+1) z ∧ A.tag d x ≠ A.tag d z ∧ A.tag d x ≠ A.tag d y := by
  have a : A.tag (d+2) x = A.tag (d+2) w := by
    by_contra b
    exact g (A.exposed p b t)
  refine ⟨?_,fun u => ?_,fun u => g (A.exposed p e u)⟩
  · by_contra b
    have c : A.tag (d+2) x = A.tag (d+2) z := by
      by_contra f
      exact g (A.exposed q f t)
    have l := A.distinct (d+1) x w z p q e b a c ⟨y,t,g⟩
    exact h (A.bridge (Or.symm p) (Or.symm q) (Ne.symm e) l rfl)
  have r := A.exposed p e u
  subst z
  rcases q with f|f <;> exact (Nat.lt_irrefl _ (G.up _ _ f))
end Cells
end Hierarchy.Hop.Weighted
