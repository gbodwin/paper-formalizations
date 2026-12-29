import SubsetFT.BypassCost
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}

open Uniform
/-- Finite union bound: the fraction of samples meeting k specified vertices
is at most k*m/n. -/
theorem loss {k : Nat} (le : k ≤ n) (m : Nat) :
    n*(bin n m - bin (n-k) m) ≤ k*m*bin n m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    cases m with
    | zero => simp [bin]
    | succ m =>
      have l : n * bin (n-(k+1)) m ≤ (m+1) * bin n (m+1) := by
        have b := Uniform.mark (n-1) m
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at b
        rw [b]
        exact Nat.mul_le_mul_left _ (Uniform.mono (by omega) _)
      have eq : bin (n-k) (m+1) = bin (n-(k+1)) (m+1) + bin (n-(k+1)) m := by
        rw [← bin.eq_3,show (n-(k+1)).succ = n-k by omega]
      have g := Nat.mul_le_mul_left n (show bin n (m+1) - bin (n-(k+1)) (m+1) ≤
          (bin n (m+1) - bin (n-k) (m+1)) + bin (n-(k+1)) m by omega)
      rw [Nat.mul_add] at g
      rw [Nat.succ_mul k,Nat.add_mul]
      exact Nat.le_trans g (Nat.add_le_add h l)

def misses (n d m : Nat) := draws ((List.finRange n).drop (d+1)) m

theorem many (n d m : Nat) :
    (misses n d m).Nodup ∧ (misses n d m).length = bin (n-(d+1)) m ∧
    ∀ R, R ∈ misses n d m → R ∈ draws (List.finRange n) m ∧
      ∀ i, i ∈ R → d < i.val := by
  have sl := List.drop_sublist (d+1) (List.finRange n)
  refine ⟨distinct ((List.nodup_finRange _).sublist sl) _,by simp [misses,Uniform.total],?_⟩
  intro R h
  obtain ⟨a,b⟩ := Uniform.mem.mp h
  refine ⟨Uniform.mem.mpr ⟨a.trans sl,b⟩,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_iff_getElem.mp (a.subset hi)
  rw [List.getElem_drop,List.getElem_finRange]
  change d < d+1+j
  omega

theorem failCount (hs : s.val = 0) (hx : x.val = 1) (ht : t.val = d)
    (big : (2+m)^2*3 + 4 ≤ d) :
    ∀ R, R ∈ misses n d m → R ∈ draws (List.finRange n) m ∧ ¬Works (graph d n) [s,t] R := by
  intro R h
  obtain ⟨a,b⟩ := (many n d m).2.2 R h
  exact ⟨a,obstruction hs hx ht (by rw [(Uniform.mem.mp a).2];exact big) b⟩
end SubsetFT.Outgoing
