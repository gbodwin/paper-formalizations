import SubsetFT.OutDraw
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}

open Uniform

open Classical in
noncomputable def successes (G : Rel n) (S : Hit.V n) (m : Nat) :=
  (draws (List.finRange n) m).filter fun R => decide (Works G S R)

/-- Success probability is at most (d+1)m/n for a uniform m-subset.
A success even allows a fresh choice of cutoff and arcs after seeing the draw. -/
theorem successBound (hs : s.val = 0) (hx : x.val = 1) (ht : t.val = d)
    (big : (2+m)^2*3 + 4 ≤ d) :
    n*(successes (graph d n) [s,t] m).length ≤ (d+1)*m*bin n m := by
  classical
  let A := successes (graph d n) [s,t] m
  let T := draws (List.finRange n) m
  have bad := failCount hs hx ht big
  obtain ⟨nd,l,_⟩ := many n d m
  have good : A ⊆ T := fun _ h => (List.mem_filter.mp h).1
  have uniq : (A ++ misses n d m).Nodup := by
    refine List.nodup_append.mpr ⟨(distinct (List.nodup_finRange n) m).sublist
      List.filter_sublist,nd,?_⟩
    rintro R h _ j rfl
    exact (bad R j).2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have limit := uniq.length_le_of_subset (l₂ := T)
    (fun R h => (List.mem_append.mp h).elim (fun a => good a) (fun b => (bad R b).1))
  unfold T at limit
  rw [List.length_append,l,Uniform.total,List.length_finRange] at limit
  exact Nat.le_trans (Nat.mul_le_mul_left n
    (show A.length ≤ bin n m - bin (n-(d+1)) m by omega)) (loss (by omega) m)

theorem unlikely (hs : s.val = 0) (hx : x.val = 1) (ht : t.val = d)
    (big : (2+m)^2*3 + 4 ≤ d) (small : 2*((d+1)*m) < n) :
    ¬Likely n m 2 (Works (graph d n) [s,t]) := by
  rintro ⟨le,E,g,h⟩
  have bad := failCount hs hx ht big
  obtain ⟨nd,l,_⟩ := many n d m
  have sub : misses n d m ⊆ E := by
    intro R b
    exact Classical.byContradiction (fun k => (bad R b).2 (h R (bad R b).1 k))
  have sz := nd.length_le_of_subset sub
  rw [l] at sz
  have lo : bin n m ≤ 2*(bin n m - bin (n-(d+1)) m) := by omega
  have j := Nat.le_trans (Nat.mul_le_mul_left n lo) (by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 2 (loss (show d+1 ≤ n by omega) m))
  rw [← Nat.mul_assoc 2] at j
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right small (Uniform.positive le)) j

def last (M : Nat) := (2+M)^2*3 + 4

/-- With two terminals, every sample size bounded by any fixed M fails
on the same family. Every sufficiently large graph size is allowed. -/
theorem outgoingFails (M n : Nat) (pad : 2*(last M + 1)*(M+1) ≤ n) :
    ∃ s x t : Fin n, s.val = 0 ∧ x.val = 1 ∧ t.val = last M ∧ [s,t].Nodup ∧
      DAG (graph (last M) n) ∧ Best (graph (last M) n) (unit n) s t 2 ∧
      Within (cut (graph (last M) n) (.vertex x)) (unit n) s t (n/2) ∧
      ∀ m, m ≤ M →
        n*(successes (graph (last M) n) [s,t] m).length ≤ (last M+1)*m*bin n m ∧
        ¬Likely n m 2 (Works (graph (last M) n) [s,t]) := by
  rw [Nat.mul_succ] at pad
  have d : 4 ≤ last M := by unfold last;omega
  let s : Fin n := ⟨0,by omega⟩
  let x : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨last M,by omega⟩
  have hs : s.val = 0 := rfl
  have hx : x.val = 1 := rfl
  have ht : t.val = last M := rfl
  refine ⟨s,x,t,hs,hx,ht,by simp [show s ≠ t by omega],acyclic _ _,
    two hs hx d d (Nat.le_refl _),⟨_,chain hs hx (by omega) (Nat.le_of_eq ht),by omega⟩,?_⟩
  intro m le
  have big : (2+m)^2*3 + 4 ≤ last M :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left le 2) 2)) _
  have sm : 2*((last M+1)*m) < n := by
    rw [← Nat.mul_assoc]
    have := Nat.mul_le_mul_left (2*(last M+1)) le
    omega
  exact ⟨successBound hs hx ht big,unlikely hs hx ht big sm⟩
end SubsetFT.Outgoing
