import SampledRate
import TreeMass
import EveryTree
import TraceExact
import SharpDirected
import TableBounds

/- Directed hereditary arc lower bound, §10 p.33. Write N for the number
   of vertices. We have 2^g ≤ N and fourth-power loss O(g²). -/
namespace PathDiscrepancy.SharpDirected
open Ordered Grid Finset

theorem family (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (trace : LarsenTrace.{0,0}) (m : ℕ) :
    ∃ (C : Finset R) (K : Finset (Site C)) (G : Finset (K × K)) (l : K → ℕ) (g : ℕ),
      let N := Fintype.card (K × Bool)
      m ≤ N ∧ 1 ≤ g ∧ 2^g ≤ N ∧
      (∀ x y, graph G l x y → x.2 ≠ y.2) ∧
      Table R (graph G l) N (16*(2*(2^68*g^2))) := by
  obtain ⟨C,K,G,l,g,h,p,q,_,b⟩ := raw_family_grid (R := R) trace m
  have size : Fintype.card (K × Bool) = 2*K.card := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm]
  refine ⟨C,K,G,l,g,?_⟩
  dsimp only
  rw [size]
  refine ⟨by omega,p,?_,bipartite _,transfer b⟩
  calc
    2^g = 2^(g-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel p]
    _ ≤ _ := by omega

end PathDiscrepancy.SharpDirected
