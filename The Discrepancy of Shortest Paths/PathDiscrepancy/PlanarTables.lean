import PathDiscrepancy.SplitPlane
import PathDiscrepancy.Alignment

/-! Theorems 1.5 and 6.1, with the approved ordered splitting of
Observation 3.4. One vertex set is the support of the straight drawing.
The split graph has exactly twice that many vertices and is bipartite.
The size in each discrepancy inequality counts that graph's own vertices. -/
namespace PathDiscrepancy
open Finset Ordered

theorem lowerWitness.double {V I : Type*} [DecidableEq V] {P : Finset I}
    {S : Finset V} {row : I → Finset V} {n B : ℕ} (h : lowerWitness P S row n B) :
    lowerWitness P S row (2*n) (2*B) := by
  obtain ⟨Y,sub,bad⟩ := h
  refine ⟨Y,sub,fun c => ?_⟩
  obtain ⟨i,hi,t⟩ := bad c
  exact ⟨i,hi,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t⟩

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {R : Type*} [Field R] [LinearOrder R]

theorem Ordered.SplitTable.double {G : Finset (V × V)} {l : V → ℕ} {n B : ℕ}
    (h : SplitTable R G l n B) : SplitTable R G l (2*n) (2*B) := by
  obtain ⟨d,T,p,s,u,v,e⟩ := h
  exact ⟨d,T,p,s,u,v.double,e.double⟩

namespace Grid
open PathDiscrepancy.Grid.Dyadic

/-- Joint external sampling consequences described in [14] for the
unbounded sequence with L = 2^k. The extraction of no ties, vertex load
and two-point multiplicities is explicit in Sample. -/
def Sampling (R : Type*) [Field R] [LinearOrder R] :=
  ∀ m, ∃ k, m ≤ k ∧ Nonempty (Sample R k)

def AllPairs (R : Type*) [Field R] [LinearOrder R] (n : ℕ) :=
  ∃ (C : Finset R) (K : Finset (Site C)) (E : Finset Edge) (ψ : ℕ → R) (g : ℕ),
    n ≤ K.card ∧ 1 ≤ g ∧ 2^(g-1) ≤ K.card ∧
    Fintype.card (K × Bool) = 2*K.card ∧
    Plane E ψ K ∧ DrawnSplit E ψ K ∧
    (∀ u v, graph (links E ψ K) (index K) u v → u.2 ≠ v.2) ∧
    BaseTable R (links E ψ K) (index K) K.card (coefficient 1048576 2 g) ∧
    SplitTable R (links E ψ K) (index K) (Fintype.card (K × Bool)) (2*coefficient 1048576 2 g)

theorem planar_all_pairs [IsStrictOrderedRing R] (trace : LarsenTrace.{0,0})
    (external : Sampling R) (n : ℕ) : AllPairs R n := by
  obtain ⟨k,hk,⟨s⟩⟩ := external (max 32 n)
  have large : 32 ≤ k := by omega
  have size : n ≤ total k :=
    (show n ≤ k by omega).trans ((Nat.lt_two_pow_self).le.trans (logs large).1)
  obtain ⟨h,hl,hd⟩ := sample_input large s size
  obtain ⟨C,K,lo,log,plane,base,split⟩ := board_bound trace h hl hd
  have card : Fintype.card (K × Bool) = 2*K.card := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm]
  refine ⟨C,K,_,_,h.g,lo,h.gp,log,card,plane,plane.split,bipartite _,base,?_⟩
  rw [card]
  exact split.double

end Grid
end PathDiscrepancy
