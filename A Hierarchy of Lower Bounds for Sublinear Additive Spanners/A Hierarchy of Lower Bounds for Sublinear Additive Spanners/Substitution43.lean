import Original43
set_option autoImplicit false
open Detour43
namespace Hierarchy.Hop.Weighted
variable {V W : Type} {F : Weighted W} {G : Weighted V} {K d : ℕ} {x y z : V}

/-- A single substitution into a simple layered quotient. A fiber may
be a single exterior vertex, or contain one standard or reversed copy.
The map to the child forgets the copy name. Outside ports have no
inner copy sharing them. The assumptions involve only this new level. -/
structure Substitution (G : Weighted V) (B : Cells F K) where
  index : V → ℕ
  loc : V → W
  put : ℕ → W → V
  back : ∀ x, put (index x) (loc x) = x
  height : ℕ → ℕ
  seam : ℕ → ℕ → V
  inside : ∀ x y, G.Adjacent x y → index x = index y → F.Adjacent (loc x) (loc y)
  between : ∀ x y, G.Adjacent x y → index x ≠ index y →
    Adj (height (index x)) (height (index y))
  glue : ∀ x y, G.Adjacent x y → index x ≠ index y → seam (index x) (index y) = x
  free : ∀ x y, G.Adjacent x y → index x ≠ index y → ∀ d, d+1=K →
    ∀ z, index x = index z → B.tag d (loc x) = B.tag d (loc z) → x = z
  ports : ∀ x y z, G.Adjacent x y → G.Adjacent x z →
    index x ≠ index y → index x ≠ index z →
    (∃ u, index x = index u ∧ x ≠ u) → index y = index z

namespace Substitution
variable {B : Cells F K} (P : Substitution G B)

def name (d : ℕ) (x : V) :=
  if d ≤ K then Nat.pair (P.index x) (B.tag d (P.loc x)) else 0

theorem eq (h : d ≤ K) : P.name d x = P.name d y ↔
    P.index x = P.index y ∧ B.tag d (P.loc x) = B.tag d (P.loc y) := by
  simp only [name,ite_eq_left h,Nat.pair_eq_pair]

theorem eqK : P.name K x = P.name K y ↔ P.index x = P.index y := by
  rw [P.eq le_rfl]
  exact ⟨And.left,fun h => ⟨h,B.root _ _⟩⟩

theorem same (i : P.index x = P.index y) (l : P.loc x = P.loc y) : x = y :=
  (P.back x).symm.trans (by rw [i,l,P.back])

theorem bound (n : P.name d x ≠ P.name d y) : d ≤ K := by
  by_contra h
  exact n (by simp [name,h])

theorem inner (h : d < K) (n : P.name d x ≠ P.name d y)
    (m : P.name (d+1) x = P.name (d+1) y) :
    P.index x = P.index y ∧ B.tag d (P.loc x) ≠ B.tag d (P.loc y) ∧
    B.tag (d+1) (P.loc x) = B.tag (d+1) (P.loc y) := by
  obtain ⟨i,l⟩ := (P.eq h).mp m
  exact ⟨i,fun g => n ((P.eq h.le).mpr ⟨i,g⟩),l⟩

def build : Cells G (K+1) where
  tag := P.name
  above d a := if d < K then Nat.pair a.unpair.1 (B.above d a.unpair.2) else 0
  layer d a := if d < K then B.layer d a.unpair.2 else P.height a.unpair.1
  attach d a b := if d < K then P.put a.unpair.1 (B.attach d a.unpair.2 b.unpair.2)
    else P.seam a.unpair.1 b.unpair.1
  atom := by
    intro x y q
    obtain ⟨i,l⟩ := (P.eq (Nat.zero_le K)).mp q
    exact P.same i (B.atom l)
  root x y := by simp [name]
  parent d x := by
    by_cases h : d < K
    · simp [name,h,h.le,show d+1 ≤ K from h,B.parent]
    simp [name,h,show ¬d+1 ≤ K by omega]
  layered d x y e n m := by
    rcases (P.bound n).eq_or_lt with rfl|h
    · simpa [name] using P.between x y e (mt P.eqK.mpr n)
    obtain ⟨i,u,v⟩ := P.inner h n m
    simpa [name,h,h.le] using B.layered d _ _ (P.inside _ _ e i) u v
  endpoint d x y e n m := by
    rcases (P.bound n).eq_or_lt with rfl|h
    · simpa [name] using P.glue x y e (mt P.eqK.mpr n)
    obtain ⟨i,u,v⟩ := P.inner h n m
    simp only [name,ite_eq_left h.le,ite_eq_left h,Nat.unpair_pair]
    rw [B.endpoint d _ _ (P.inside _ _ e i) u v,P.back]
  portAtom d x y e n m z w := by
    have a := P.bound n
    obtain ⟨j,q⟩ := (P.eq (show d ≤ K by omega)).mp w
    rcases a.eq_or_lt with h|h
    · have r : P.index x ≠ P.index y := by
        apply mt P.eqK.mpr
        rw [h] at n
        exact n
      exact P.free x y e r d h z j q
    obtain ⟨i,u,v⟩ := P.inner h n m
    exact P.same j (B.portAtom _ _ _ (P.inside _ _ e i) u v _ q)
  distinct d x y z e f n m u v g := by
    obtain ⟨a,b,c⟩ := g
    rcases (P.bound n).eq_or_lt with rfl|h
    · exact P.eqK.mpr (P.ports x y z e f (mt P.eqK.mpr n) (mt P.eqK.mpr m)
        ⟨a,P.eqK.mp b,c⟩)
    obtain ⟨i,t,r⟩ := P.inner h n u
    obtain ⟨j,w,s⟩ := P.inner h m v
    obtain ⟨l,q⟩ := (P.eq h.le).mp b
    exact (P.eq h.le).mpr ⟨i.symm.trans j,B.distinct d _ _ _ (P.inside _ _ e i)
      (P.inside _ _ f j) t w r s ⟨P.loc a,q,fun t => c (P.same l t)⟩⟩
end Substitution

/-- The initial singleton, before substituting the first layered graph. -/
def seed (G : Weighted PUnit) : Cells G 0 where
  tag _ _ := 0
  above _ _ := 0
  layer _ _ := 0
  attach _ _ _ := PUnit.unit
  atom := fun _ _ _ => Subsingleton.elim _ _
  root _ _ := rfl
  parent _ _ := rfl
  layered _ _ _ _ h := (h rfl).elim
  endpoint _ _ _ _ h := (h rfl).elim
  portAtom _ _ _ _ h := (h rfl).elim
  distinct _ _ _ _ _ _ h := (h rfl).elim
end Hierarchy.Hop.Weighted
