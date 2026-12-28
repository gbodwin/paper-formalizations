import SpannerBudget
import Joined
namespace IndependentReadback
open RestorableShortestPaths Distributed Local Truncated Blocks DeliveryBudget CheckSpannerBudget
open RestorableShortestPaths.Distributed.Additive RestorableShortestPaths.Distributed.Sample
variable {n m D c σ f : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {x y : Fin n} {edge : Fin m → Arc (Fin n)} {S : Finset (Fin n)}

def finalBit (b : Block) := decide (b.getLast? = some (some [true]))
def eitherEnd (a b : Block) := finalBit a || finalBit b

theorem last (pre : Block) (v : Notices n) (u w : Fin n) :
    finalBit (pre ++ lastSlot v u w) = v u w := by
  cases eq : v u w <;> simp [finalBit,lastSlot,eq]

theorem pair (hp : Input G P) (ha : G.adj x y) (prefix₁ prefix₂ : Block) (v : Notices n) :
    eitherEnd (prefix₁ ++ lastSlot v x y) (prefix₂ ++ lastSlot v y x) = true ↔
      (graphOf (accepted P v)).adj x y := by
  rw [←accepted_known hp v x y,eitherEnd,last,last]
  simp [acknowledge,(hp x y).mpr ha]

theorem preserver₂ (hp : Input G P) (ha : G.adj x y) (z : Tape₂ n m c σ) :
    eitherEnd (all₂ P edge D S z x y) (all₂ P edge D S z y x) = true ↔
      (graphOf (accepted P (PortExecution.outputs₂ P edge c (pipeline n σ D 2) S z))).adj x y :=
  pair hp ha _ _ _

theorem preserver₃ (hp : Input G P) (ha : G.adj x y) (z : Tape₃ n m c σ) :
    eitherEnd (all₃ P edge D S z x y) (all₃ P edge D S z y x) = true ↔
      (graphOf (accepted P (PortExecution.outputs₃ P edge c (pipeline n σ D 8) S z))).adj x y :=
  pair hp ha _ _ _

def incident (b : Block) := decide (some [true] ∈ b.take 2)
def joined (a b : Block) := eitherEnd a b || incident a || incident b

theorem flags (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) (x : Fin n) (b : Block) :
    incident (signals P C f x ++ b) = true ↔
      bit C x = true ∨ short (P x) (bit C) f = true := by
  cases h : bit C x <;> cases k : short (P x) (bit C) f <;> simp [incident,signals,h,k]

theorem additive (hp : Input G P) (ha : G.adj x y) (C : Finset (Fin n))
    (prefix₁ prefix₂ : Block) (v : Notices n) :
    joined (signals P C f x ++ (prefix₁ ++ lastSlot v x y))
      (signals P C f y ++ (prefix₂ ++ lastSlot v y x)) = true ↔
      (assembled P C f (accepted P v)).adj x y := by
  rw [joined,Bool.or_eq_true,Bool.or_eq_true,flags,flags,←List.append_assoc,
    ←List.append_assoc,pair hp ha]
  simp only [assembled,Graph.join,endpoint_rule hp ha]
  tauto

theorem spanner₂ (hp : Input G P) (ha : G.adj x y) (z : Coin n 2 × Random₂ n m c) :
    let C := centers z.1
    let v := PortExecution.outputs₂ P edge (c+2) (pipeline n (quota n 2 c) D 2) C z.2
    joined (signals P C 2 x ++ all₂ P edge D C z.2 x y)
      (signals P C 2 y ++ all₂ P edge D C z.2 y x) = true ↔
      (assembled P C 2 (accepted P v)).adj x y :=
  additive hp ha _ _ _ _

theorem spanner₃ (hp : Input G P) (ha : G.adj x y) (z : Coin n 8 × Random₃ n m c) :
    let C := centers z.1
    let v := PortExecution.outputs₃ P edge (c+2) (pipeline n (quota n 8 c) D 8) C z.2
    joined (signals P C 3 x ++ all₃ P edge D C z.2 x y)
      (signals P C 3 y ++ all₃ P edge D C z.2 y x) = true ↔
      (assembled P C 3 (accepted P v)).adj x y :=
  additive hp ha _ _ _ _

#print axioms preserver₂
#print axioms preserver₃
#print axioms spanner₂
#print axioms spanner₃
end IndependentReadback
