import Bounds16
noncomputable section
open Finset
namespace GraphRegularity.ScanFailure
open Appendix

abbrev State := (I → ℝ) × (I → ℝ) × Mat I
def region (u v : ℝ) := {z : State | Feasible unitD u v z.1 z.2.1 z.2.2}

theorem bounded (u v : ℝ) : region u v ⊆ Set.Icc (0 : State) 1 := by
  intro z hz
  obtain ⟨hs,ht,hx,_⟩ := hz
  exact ⟨⟨fun i => (hs i).1,fun i => (ht i).1,fun p => (hx p).1⟩,
    fun i => (hs i).2,fun i => (ht i).2,fun p => (hx p).2.1.trans (hs _).2⟩

theorem closed (u v : ℝ) : IsClosed (region u v) := by
  unfold region Feasible
  simp only [Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro i) | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

theorem compact (u v : ℝ) : IsCompact (region u v) :=
  isCompact_Icc.of_isClosed_subset (closed u v) (bounded u v)

theorem inhabited {u v : ℝ} (hu : Guess u) (hv : Guess v) : (region u v).Nonempty := by
  refine ⟨(fun _ => u/3,fun _ => v/3,fun _ => u*v/9),?_⟩
  change Feasible unitD u v _ _ _
  simp [Feasible,unitD,I]
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> norm_num

theorem attained (b : Bool) (l : ℝ) {u v : ℝ} (hu : Guess u) (hv : Guess v) :
    ∃ s t x, Best b l u v s t x := by
  let f := fun z : State => obj (signed b) unitD l u v z.2.2
  have hc : Continuous f := by unfold f obj; fun_prop
  obtain ⟨z,hz,hm⟩ := (compact u v).exists_isMaxOn (inhabited hu hv) hc.continuousOn
  exact ⟨z.1,z.2.1,z.2.2,hz,fun a c y hy => hm (a := (a,c,y)) hy⟩

end GraphRegularity.ScanFailure
