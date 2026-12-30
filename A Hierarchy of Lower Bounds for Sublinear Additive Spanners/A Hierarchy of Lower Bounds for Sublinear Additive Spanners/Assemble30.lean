import Stretch30
import Draw30
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary
variable {V : Type} {G S : Graph V} {E D : Edges V}
  {A B : Set V} {x y : V} {K R L ℓ C I n : ℕ}
open Finset
variable [Fintype V]

def cost30 (G : Graph V) (K R : ℕ) (s : History V) :=
  (K+1)*Fintype.card V+∑ i ∈ range (K+1), charge30 G K (R+2) i s

theorem assemble30 (G : Graph V) (K R : ℕ) (s : History V) :
    ∃ E : Edges V, E.card≤cost30 G K R s ∧ Nonempty (Truncated G (subgraph G E) K R) := by
  let A := centers s K
  have empty : A (K+1)=∅ := by simp [A,centers]
  have buy (i : ℕ) : ∃ E : Edges V,
      E.card ≤ Fintype.card V+charge30 G K (R+2) i s ∧
      Pivot G (subgraph G E) (A (i+1)) ((R+2)^i) ∧
      Join G (subgraph G E) (A i) (A (i+1)) ((R+2)^i) 0 0 := by
    obtain ⟨f,c,p⟩ := clipped G (A (i+1)) ((R+2)^i)
    have h : ∃ D : Edges V, D.card ≤ charge30 G K (R+2) i s ∧
        Join G (subgraph G D) (A i) (A (i+1)) ((R+2)^i) 0 0 := by
      by_cases u : i=K
      · subst i
        rw [empty,show A K=(pool s K : Set V) by simp [A,centers]]
        simpa [charge30,factor30,Nat.mul_comm] using terminal G (pool s K) ((R+2)^K)
      obtain ⟨E,e,g⟩ := join_exact G (A i) (A (i+1)) ((R+2)^i)
      refine ⟨E,e.trans ?_,g⟩
      by_cases t : i<K
      · simp [A,centers,t.le,show i+1 ≤ K by omega,charge30,u,factor30,Nat.mul_comm]
      have z : pairs G (A i) (A (i+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        have g := member hq
        simp [A,centers,show ¬i ≤ K by omega] at g
      simp [z]
    obtain ⟨D,e,j⟩ := h
    exact ⟨f ∪ D,(card_union_le _ _).trans (Nat.add_le_add c e),
      pivotLift p subset_union_left,j.enlarge subset_union_right⟩
  choose buy cost good using buy
  let E := (range (K+1)).biUnion buy
  have sub (i : ℕ) (hi : i≤K) : buy i ⊆ E :=
    subset_biUnion_of_mem buy (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨E,?_,⟨A,fun _ _ e => e.1,by simp [A,centers,pool],
    fun i h => pivotLift (good i).1 (sub i h),
    fun i h => (good i).2.enlarge (sub i h),empty⟩⟩
  apply le_trans card_biUnion_le
  simpa only [cost30,sum_add_distrib,sum_const,card_range,smul_eq_mul] using
    sum_le_sum (s:=range (K+1)) (fun i _ => cost i)

end Preliminary
end
