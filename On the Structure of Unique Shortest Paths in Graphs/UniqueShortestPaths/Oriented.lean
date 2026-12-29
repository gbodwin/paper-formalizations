import UniqueShortestPaths.Atlas

/-! Coherent orientation in the triangulated (Δ-complex) sense.
Each actual closed triangle embeds. Any two triangles sharing a wall induce
opposite orientations there, using the same barycentric ordering on that
wall. The presentation map has the quotient topology. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Function Set Metric
open scoped Classical unitInterval
variable {F : Type*}
namespace Scheme
open Polar Equiv.Perm
variable (s : Scheme F) (a : Frame)

theorem triangle (x : F) : IsClosedEmbedding (s.put x) :=
  (s.put_cont x).isClosedEmbedding fun _ _ h => ((s.put_eq _ _ _ _).mp h).1

theorem interior_only {x y : F} {t u : Tri} (hp : ∀ i, 0 < t.val i)
    (he : s.put x t = s.put y u) : x = y := by
  have h := ((s.put_eq _ _ _ _).mp he).2
  clear he
  induction h with
  | rel _ _ h =>
    obtain ⟨i,hi,_⟩ := h
    exact ((hp i).ne' (Finset.mem_filter.mp hi).2).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

def boundarySign (x : F) (i : Axis) : Bool := xor (s.sign x) (decide (i.val % 2 = 1))

theorem opposite_sides (x : F) (i : Axis) :
    s.boundarySign (s.cross i x) i = !(s.boundarySign x i) := by
  simp only [boundarySign,s.flip]
  cases s.sign x <;> fin_cases i <;> rfl

theorem incident {x y : F} {t u : Tri} {i : Axis}
    (hi : t.val i = 0) (hp : ∀ j, j ≠ i → 0 < t.val j) :
    s.put x t = s.put y u ↔ t = u ∧ (y = x ∨ y = s.cross i x) := by
  rw [put_eq]
  refine and_congr_right fun _ => ⟨fun e => ?_,?_⟩
  · have h (j : Axis) (hj : j ∈ zeroes t) : j = i := by
      by_contra hn
      exact (hp j hn).ne' (Finset.mem_filter.mp hj).2
    exact (s.only_wall h e).imp_right And.right
  rintro (rfl|rfl)
  · exact .refl _
  exact .rel _ _ ⟨i,by simp [zeroes,hi],rfl⟩

theorem distinct_neighbor (x : F) (i : Axis) : s.cross i x ≠ x := by
  intro h
  have e := s.flip i x
  rw [h] at e
  cases s.sign x <;> simp_all

theorem topology [TopologicalSpace F] [DiscreteTopology F] [Finite F] :
    IsQuotientMap (fun p : F × Tri => s.put p.1 p.2) := by
  apply IsQuotientMap.of_surjective_continuous _
    (continuous_prod_of_discrete_left.mpr fun f => s.put_cont f)
  intro z
  obtain ⟨x,t,h⟩ := s.cover z
  exact ⟨(x,t),h⟩

end Scheme
end UniqueShortestPaths.Surface
