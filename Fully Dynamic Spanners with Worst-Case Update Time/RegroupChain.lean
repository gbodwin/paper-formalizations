import RegroupRows
import Mathlib.Data.Fintype.Prod
namespace DynamicSpanners.Regroup
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Capacity after keeping at most one short block per vertex.
The residual is directed and can have reverse witnesses. -/
def Fits (K : ℕ) (G : Graph V) (F : Book V) :=
  Describes G F ∧ F.card*K ≤ Fintype.card V*K + 2*G.card

noncomputable def answer (G : Graph V) (F J : Book V) (S : Finset V) (d : ℕ) :=
  emit G F S ∪ (emit (residual d F) J S ∪ residual d J)

omit [Fintype V] in
/-- Spokes cost one per block. Representative buckets are pooled at each level.
No multiplication of stretch occurs at the recursive call. -/
theorem twice {G : Graph V} {F J : Book V} {S : Finset V} {d : ℕ}
    (h : Describes G F) (j : Describes (residual d F) J)
    (hit : Hit d F S) (more : Hit d J S) :
    Spanner 5 G (answer G F J S d) ∧
    (answer G F J S d).card ≤ F.card + J.card + 2*S.card^2 + J.card*d := by
  obtain ⟨a,b⟩ := contained h S d
  obtain ⟨c,e⟩ := contained j S d
  have endCov : Covers 5 (residual d J) (residual d J) :=
    fun _ _ z => ⟨1,by decide,.step z (.nil _)⟩
  refine ⟨adjacency (sub_union a ((sub_union c e).trans b))
    (splice (cover h hit) (splice (cover j more) endCov)),?_⟩
  exact ((card_union_le ..).trans (Nat.add_le_add (size ..)
    ((card_union_le ..).trans (Nat.add_le_add (size ..) (mass ..))))).trans (le_of_eq (by ring))

omit [LinearOrder V] in
theorem denseBound (G : Graph V) : G.card ≤ Fintype.card V ^ 2 := by
  apply (card_le_card (subset_univ _)).trans
  rw [card_univ,Fintype.card_prod,Nat.pow_two]

theorem capacity {G : Graph V} {F J : Book V} {K d U W : ℕ} (pos : 0 < K)
    (a : Fits K G F) (b : Fits K (residual d F) J)
    (one : Fintype.card V*K + 2*Fintype.card V^2 ≤ U*K)
    (two : Fintype.card V*K + 2*(U*d) ≤ W*K) :
    F.card ≤ U ∧ J.card ≤ W := by
  have f := Nat.le_of_mul_le_mul_right (a.2.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (denseBound _)) _).trans one)) pos
  exact ⟨f,Nat.le_of_mul_le_mul_right (b.2.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 ((mass d F).trans (Nat.mul_le_mul_right _ f))) _).trans two)) pos⟩

theorem choose {G : Graph V} {F J : Book V} {K d U W z : ℕ} {S : Finset V}
    (pos : 0 < K) (a : Fits K G F) (b : Fits K (residual d F) J)
    (firstCap : Fintype.card V*K + 2*Fintype.card V^2 ≤ U*K)
    (nextCap : Fintype.card V*K + 2*(U*d) ≤ W*K)
    (hit : Hit d (F ∪ J) S) (bound : S.card ≤ z) :
    Spanner 5 G (answer G F J S d) ∧
    (answer G F J S d).card ≤ U + W + 2*z^2 + W*d := by
  obtain ⟨f,j⟩ := capacity pos a b firstCap nextCap
  obtain ⟨span,sz⟩ := twice a.1 b.1 (fun r h => hit r (mem_union_left _ h))
    (fun r h => hit r (mem_union_right _ h))
  exact ⟨span,sz.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add f j)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2))) (Nat.mul_le_mul_right _ j))⟩
end DynamicSpanners.Regroup
