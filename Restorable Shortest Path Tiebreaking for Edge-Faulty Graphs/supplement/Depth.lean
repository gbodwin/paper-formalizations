import Observation
import Mathlib.Data.Nat.Sqrt

namespace DepthAudit
open RestorableShortestPaths AppendixTree Comb Lower IndependentObservation

-- The common distance is attained at every leaf of the finite graph.
theorem physical {ds : List ℕ} (p : Leaf ds) :
    distance (finite ds) (root p) (tip p) = some ds.sum := by
  have h : Shortest (finite ds) (root p) (tip p) (p.path.map (promote p)) := by
    refine ⟨lift_walk (F:=[]) p (by simp [Valid]) (route p),?_⟩
    intro q hq
    have hw := forget_walk (F:=[]) p (r:=q) (x:=root p) (y:=tip p) hq
    rw [Graph.without_nil,root_val,tip_val] at hw
    simpa using (shortest p).min _ hw
  rw [h.distance,List.length_map,uniform_path_length]

theorem attained {ds : List ℕ} (h : Exact ds) : Nonempty (Leaf ds) := by
  obtain ⟨t,ht,he⟩ := parameters ds h
  exact ⟨he.symm ▸ firstLeaf ht ds.length⟩

theorem units (f : ℕ) : (widths 1 f).sum = f := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [widths,one_pow,List.sum_cons,ih,Nat.add_comm 1]

theorem cases_exact (d : ℕ) (ds : List ℕ) (h : Exact (d::ds)) :
    (d = 1 ∧ (d::ds).sum = ds.length+1) ∨
    (2 ≤ d ∧ (d::ds).sum ≤ 2*d) := by
  obtain ⟨t,ht,he⟩ := parameters _ h
  have top : d = t^(2^ds.length) := (List.cons.inj (by
    simpa only [List.length_cons,widths] using he :
      d::ds = t^(2^ds.length)::widths t ds.length)).1
  by_cases u : t=1
  · subst t
    exact Or.inl ⟨by simpa using top, (congrArg List.sum he).trans (units _)⟩
  · have two : 2 ≤ t := by omega
    have hd : 2 ≤ d := by
      rw [top]
      exact two.trans (by simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2^ds.length from Nat.two_pow_pos _))
    refine Or.inr ⟨hd, (congrArg List.sum he).trans_le ?_⟩
    rw [List.length_cons,top]
    exact widths_depth two ds.length

theorem observation1a (d : ℕ) (ds : List ℕ) (h : Exact (d::ds)) :
    Nonempty (Leaf (d::ds)) ∧
    (∀ p : Leaf (d::ds), distance (finite (d::ds)) (root p) (tip p) = some (d::ds).sum) ∧
    (d = 1 → (d::ds).sum = ds.length+1) ∧
    (2 ≤ d → (d::ds).sum ≤ 2*d) := by
  refine ⟨attained h,fun p => physical p,?_⟩
  rcases cases_exact d ds h with ⟨hd,e⟩ | ⟨hd,e⟩ <;> constructor <;> intro h' <;> omega

-- A finite diagnostic only. No rounded version of the statement is assumed.
theorem floor_example :
    Nat.sqrt 2 = 1 ∧ Nat.sqrt 1 = 1 ∧ ¬ Exact [2,1,1,1] ∧
    Nonempty (Leaf [2,1,1,1]) ∧
    (∀ p : Leaf [2,1,1,1], distance (finite [2,1,1,1]) (root p) (tip p) = some 5) ∧
    5 > 2*(2:ℕ) := by
  refine ⟨(Nat.eq_sqrt.mpr (by decide)).symm,Nat.sqrt_one,?_,⟨.branch 0 (.branch 0 (.branch 0 (.branch 0 .stop)))⟩,
    fun p => physical p,by decide⟩
  simp [Exact]

#print axioms physical
#print axioms observation1a
#print axioms floor_example
end DepthAudit

