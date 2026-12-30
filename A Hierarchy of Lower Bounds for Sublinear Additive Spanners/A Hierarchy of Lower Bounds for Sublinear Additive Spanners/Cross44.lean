import Unique41
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
variable {V Q : Type} {G : Weighted V} {K l d N T i n m : ℕ} {A : G.Cells K}
  {P : A.Queries l Q} {q : Q} {x y u v : V}

def Pass (G : Weighted V) (x y z : V) := G.Path x z 0 ∧ G.Path z y 0

theorem throughCell (R : Rail P q d N T x y) (inside : Inside A x y T (d+1))
    (ht : 0<T) (a : 0 < i) (b : i<N)
    (p : Pass G x y u) (e : R.atLevel u=i) : Pass G (R.entry i) (R.exit i) u := by
  have lo : R.atLevel x=0 := by
    have g := R.index 0 (Nat.zero_le _);rw [R.first] at g;exact g
  have hi : R.atLevel y=N := by
    have g := (R.same N le_rfl).trans rfl
    rw [R.last] at g;unfold Rail.atLevel;rw [g,R.index N le_rfl]
  obtain ⟨_,w⟩ := spell p.1
  obtain ⟨_,t⟩ := spell p.2
  obtain ⟨_,_,_,j,_⟩ := split R inside ht (.nil x) w p.2
    (by omega : R.atLevel x≤ i-1) (by omega)
  obtain ⟨_,_,r,_,_⟩ := split R inside ht p.1 t (.nil y) e.le (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤ i)] at j
  exact ⟨j.path,r.path⟩

theorem singleCross {k : ℕ} (hl : 2≤l) (hk : 0<k)
    (R : Rail P q k (2*l) ((2*l-1)^k) x y)
    (inside : Inside A x y ((2*l-1)^k) (k+1)) (j : ℕ) (w : j<2*l) :
    Alone A (k-1) (R.exit j) ∧ Alone A (k-1) (R.entry (j+1)) := by
  have a := inside (R.exit j) ⟨_,_,.join (R.before w.le) (R.localPath _ w.le),R.after w.le,
    Nat.pow_pos (by omega)⟩
  have b := inside (R.entry (j+1)) ⟨_,_,R.before w,.join (R.localPath _ w) (R.after w),
    Nat.pow_pos (by omega)⟩
  have n : A.tag k (R.exit j) ≠ A.tag k (R.entry (j+1)) := by
    intro e
    have h := R.index _ w
    rw [← e,R.same j w.le,R.index j w.le] at h;omega
  have z := a.trans b.symm
  constructor
  · apply A.portAtom (k-1) _ _ (.inl (R.cross _ w)) <;> simp only [show k-1+2=k+1 by omega,Nat.sub_add_cancel hk] <;> assumption
  apply A.portAtom (k-1) _ _ (.inr (R.cross _ w))
  · rw [Nat.sub_add_cancel hk];exact Ne.symm n
  rw [show k-1+2=k+1 by omega];exact z.symm

end Ports
end
