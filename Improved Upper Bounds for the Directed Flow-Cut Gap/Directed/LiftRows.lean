import Directed.LiftPotential
namespace Directed.Potential
open Finset
abbrev Col (V : Type) := V ⊕ V
abbrev Row (V : Type) := V ⊕ V ⊕ (V × V) ⊕ Unit
variable {V K : Type} [Fintype V] [LinearOrder V] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : K)

def price (z : Col V → K) (i : V) := z (.inl i)
def potential (z : Col V → K) (i : V) := z (.inr i)
def combine (x d : V → K) : Col V → K := Sum.elim x d
def atom (j t : Col V) : K := if t=j then 1 else 0
def matrix : Row V → Col V → K
  | .inl i => atom (.inl i)
  | .inr (.inl i) => atom (.inr i)
  | .inr (.inr (.inl (i,j))) => fun t =>
    if i ∈ U ∧ G i j then atom (.inr j) t - atom (.inr i) t - atom (.inl i) t else 0
  | .inr (.inr (.inr _)) => fun t => -atom (.inr b) t

def rhs : Row V → K
  | .inl _ => 4*B
  | .inr (.inl i) => limit G a i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => -1

def cost : Col V → K := Sum.elim (fun _ => -1) (fun _ => 0)

def Feasible (z : Col V → K) := LP.Primal (matrix G U b) (rhs G a B) z

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem at_atom (z : Col V → K) (j : Col V) : ∑ t, atom j t * z t = z j := by
  simp [atom,ite_mul]

omit [IsStrictOrderedRing K] [LinearOrder K] [LinearOrder V] in
theorem objective (z : Col V → K) : ∑ t, cost t * z t = -∑ i, price z i := by
  rw [Fintype.sum_sum_type]
  simp [cost,price]

theorem feasible (z : Col V → K) :
    Feasible G U a b B z ↔ Shape G U a b B (price z) (potential z) := by
  constructor
  · rintro ⟨n,c⟩
    refine ⟨fun i => n (.inl i),fun i => ?_,fun i => n (.inr i),fun i => ?_,?_,?_⟩
    · simpa only [matrix,rhs,at_atom,price] using c (.inl i)
    · simpa only [matrix,rhs,at_atom,potential] using c (.inr (.inl i))
    · intro i j hi edge
      have t := c (.inr (.inr (.inl (i,j))))
      simp only [matrix,rhs,hi,edge,and_self,↓reduceIte,sub_mul,sum_sub_distrib,at_atom] at t
      unfold potential price
      linarith
    simpa only [matrix,rhs,neg_mul,sum_neg_distrib,at_atom,potential,neg_le_neg_iff] using c (.inr (.inr (.inr ())))
  intro h
  constructor
  · rintro (i|i)
    · exact h.lo _
    exact h.nn _
  rintro (i|i|⟨i,j⟩|_)
  · simpa only [matrix,rhs,at_atom,price] using h.cap i
  · simpa only [matrix,rhs,at_atom,potential] using h.start i
  · by_cases e : i ∈ U ∧ G i j
    · have t := h.arc i j e.1 e.2
      unfold potential price at t
      simp only [matrix,rhs,e,and_self,↓reduceIte,sub_mul,sum_sub_distrib,at_atom]
      linarith
    simp [matrix,rhs,e]
  simpa only [matrix,rhs,neg_mul,sum_neg_distrib,at_atom,potential,neg_le_neg_iff] using h.last
end Directed.Potential
