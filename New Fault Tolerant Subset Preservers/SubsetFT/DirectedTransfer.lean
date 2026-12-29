import SubsetFT.ForcedGrid
namespace SubsetFT.Transfer
open Rect
variable {n k : Nat}

namespace Hard
open Label
variable {F : Hard n k} {i j h l : Fin k}


theorem size_le (F : Hard n k) : n ≤ (codec n k).nodes.length ∧
    (codec n k).nodes.length ≤ n + 21*k^3 := by
  change n ≤ (labels n k).length ∧ (labels n k).length ≤ _
  have a : 1 ≤ k := F.pos
  have b : k ≤ k*k := by simpa using Nat.mul_le_mul_left k a
  have c : k*k ≤ k*(k*k) := by simpa using Nat.mul_le_mul_right (k*k) a
  rw [size,last,Nat.mul_add k,Nat.mul_left_comm k 8,Nat.mul_one,
    show k^3 = k*(k*k) by simp [Nat.pow_succ,Nat.mul_assoc]]
  omega

theorem transfer {H : Rel (codec n k).nodes.length} {m : Nat} (hard : F.forces m)
    (pr : Preserves F.net H (unit _) (onePair (source n k) (target n k)) (single true true)) :
    AtLeast true H m := by
  let inv : Label n k → Fin n := fun z => match z with
    | base v => v
    | _ => F.s ⟨0,F.pos⟩
  apply Code.transfer base inv (fun _ => rfl) base_in (by
    intro u v e
    cases e with | old e => exact e) pr.1
  intro sub
  apply hard _ sub
  intro i j
  exact recover pr.1 ((pr.2 (.vertex (key (line (F.fail i j)))) rfl _ _ ⟨rfl,rfl⟩
    (F.limit i j)).mp ⟨_,F.path i j,Nat.le_refl _⟩)

/-- Theorems 39 and 9. The gap and the two padded list sizes are
bounded by k. No non-faulty lower bound is assumed by the library. -/
theorem theorem39 (F : Hard n k) {m : Nat} (hard : F.forces m) :
    ∃ N, n ≤ N ∧ N ≤ n + 21*k^3 ∧ ∃ (G : Rel N) (s t : Fin N),
      ∀ H, Preserves G H (unit N) (onePair s t) (single true true) → AtLeast true H m :=
  ⟨_,F.size_le.1,F.size_le.2,F.net,source n k,target n k,fun _ h => transfer hard h⟩

theorem theorem9 (F : Hard n k) {m C D : Nat} (hard : F.forces m)
    (small : k^3 ≤ C*n) (density : n^4 ≤ D*m^3) :
    ∃ N, n ≤ N ∧ N ≤ (1+21*C)*n ∧ ∃ (G : Rel N) (s t : Fin N),
      ∀ H, Preserves G H (unit N) (onePair s t) (General true) →
        ∀ E, Covers true H E → N^4 ≤ (1+21*C)^4*D*E.length^3 := by
  obtain ⟨N,lo,hi,G,s,t,h⟩ := F.theorem39 hard
  have ub : N ≤ (1+21*C)*n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega
  refine ⟨N,lo,ub,G,s,t,?_⟩
  intro H pr E cover
  have l := h H ⟨pr.1,fun f hf => pr.2 f (.inl hf)⟩ E cover
  apply Nat.le_trans (Nat.pow_le_pow_left ub _)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans density (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))
end Hard
end SubsetFT.Transfer
