import PathDiscrepancy.Gamma
import PathDiscrepancy.PlanarTables

/-! Corrected C.2 for the vertex incidence matrices. The same planar
bipartite table witnesses all three lower bounds on one size sequence. -/
namespace PathDiscrepancy.Extrema
open Finset Ordered
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def bip : Class V := fun a => ∃ side : V → Bool, ∀ x y, a x y → side x ≠ side y

def planeGraphs (R : Type*) [Field R] [LinearOrder R] : Class V := fun a =>
  ∃ (e : V → V → Prop) (x : V → ℕ) (y : V → R) (f : V → V → ℕ → R),
    (∀ u v, a u v ↔ e u v ∨ e v u) ∧ Grid.Polygonal e x y f

def benchmark (R : Type*) [Field R] [LinearOrder R] (F : Class V) (D : ℕ) :=
  ∀ (G : Matrix V → R) (A B : R), Comparison F G A B → 0 ≤ A → 0 ≤ B →
  ∀ k r : ℕ, 0 < k → Fintype.card V ≤ k*k → k*k ≤ 4*Fintype.card V →
    2*(Fintype.card V)^2 < 2^r → Result F A B D r

theorem split_maximum (tail : SignTail.{u}) {H : Finset (V × V)} {l : V → ℕ}
    {F : Class (V × Bool)} {D : ℕ} (h : SplitTable R H l (Fintype.card (V × Bool)) D)
    (member : F (graph H l)) : benchmark R F D := by
  intro G A B comp ha hb k r pos size tight enough
  apply maximum comp ha hb tail pos size tight enough
  obtain ⟨w,T,p,ws,uni,hard,_⟩ := h
  refine ⟨vertexSet T,?_,hard⟩
  exact ⟨graph H l,w,T,member,fun x y => (Ordered.symm _ x y).mp,ws,
    fun x y => geodesic p (uni x y),fun x y => ⟨(uni x y).1.1,(uni x y).1.2.1⟩,rfl⟩

open Grid
theorem three_classes (tail : SignTail.{u}) (ext : LarsenTrace.{0,0})
    (sampling : Sampling R) (n : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (g : ℕ),
      n ≤ Fintype.card (K × Bool) ∧ 1 ≤ g ∧ 2^(g-1) ≤ Fintype.card (K × Bool) ∧
      let D := 2*coefficient 1048576 2 g
      benchmark R (fun _ : (K × Bool) → (K × Bool) → Prop => True) D ∧
      benchmark R (bip (V := K × Bool)) D ∧
      benchmark R (planeGraphs (V := K × Bool) R) D := by
  obtain ⟨C,K,E,ψ,g,big,pos,log,card,_,draw,two,_,table⟩ := planar_all_pairs ext sampling n
  refine ⟨C,K,g,by omega,pos,by omega,split_maximum tail table trivial,
    split_maximum tail table ⟨Prod.snd,two⟩,?_⟩
  exact split_maximum tail table ⟨_,_,_,_,draw.1,draw.2⟩

end PathDiscrepancy.Extrema
