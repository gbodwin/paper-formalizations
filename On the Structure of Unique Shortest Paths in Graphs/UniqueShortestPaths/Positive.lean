import UniqueShortestPaths.Certificates
import UniqueShortestPaths.Segments

/-! Corollary 1.14. Add one positivity constraint per ordered arc.
The coefficients of these extra rows form a circulation. Fact 3.8
decomposes this surplus and returns it to the original comparison cone. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] {P : I → Path V}

def positiveRows (P : I → Path V) : Rows P ⊕ Arc V → Vector V :=
  Sum.elim (matrix P) (fun e => Pi.single e 1)

theorem feasible_positive (i : I) (h : Strong P) : StrictlyFeasible (positiveRows P) := by
  apply (gordan _).mpr
  rintro ⟨y,hy,hn,he⟩
  let f : Vector V := fun e => y (.inr e)
  let a : Rows P → ℝ := fun j => y (.inl j)
  have hf : 0 ≤ f := fun e => hn (.inr e)
  have ha (j) : 0 ≤ a j := hn _
  have unit : ∑ e : Arc V, f e • (Pi.single e 1 : Vector V) = f := by
    funext e
    simp [Finset.sum_apply,Pi.single_apply]
  rw [Fintype.sum_sum_type] at he
  have eq : (∑ j, a j • matrix P j) + f = 0 := by
    rw [← unit]
    exact he
  have bal (j) : incidence (matrix P j) = 0 := by
    rcases j with x|c
    · obtain ⟨hs,ht,_⟩ := x.property
      simp [matrix,hs,ht]
    obtain ⟨p,b,q,rfl,_,ht,_⟩ := c
    simp [matrix,Path.source,Path.target,ht]
  have hz := congrArg incidence eq
  simp only [map_add,map_sum,map_smul,bal,smul_zero,sum_const_zero,zero_add,map_zero] at hz
  have flow : IsFlow (P i).source (P i).target 0 f := ⟨le_rfl,hf,by simp [hz]⟩
  obtain ⟨z,hz',hsum⟩ := represent_difference P i (decompose flow)
  rw [zero_smul,sub_zero] at hsum
  apply (gordan _).mp (complete_graph h)
  refine ⟨fun j => a j + z j,?_,fun j => add_nonneg (ha _) (hz' _),?_⟩
  · intro e
    have az (j) : a j = 0 ∧ z j = 0 := by
      have hj : a j + z j = 0 := congrFun e j
      exact ⟨by linarith [ha j,hz' j],by linarith [ha j,hz' j]⟩
    have fz : f = 0 := by
      rw [← hsum]
      exact sum_eq_zero fun j _ => by rw [(az j).2,zero_smul]
    apply hy
    funext j
    rcases j with j|j
    · exact (az j).1
    exact congrFun fz j
  simp only [add_smul,sum_add_distrib,hsum,eq]

/-- The complete loopless host can have strictly positive weights. -/
theorem corollary_1_14 (h : Strong P) :
    ∃ w : Vector V, (∀ e, 0 < w e) ∧ Realizes P Set.univ w := by
  cases isEmpty_or_nonempty I with
  | inl hi => exact ⟨fun _ => 1,fun _ => zero_lt_one,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨w,hw'⟩ := feasible_positive hi.some h
    have hw (j) : 0 < matrix P j ⬝ᵥ w := hw' (.inl j)
    have hs := (strong_regular h).1
    refine ⟨w,fun e => ?_,?_⟩
    · simpa [positiveRows,dotProduct,Pi.single_apply] using hw' (.inr e)
    refine fun i => ⟨⟨Path.simple_proper (hs i),fun _ _ => Set.mem_univ _⟩,?_⟩
    intro q hq h1 h2 hn
    have hf := walk_flow q
    rw [h1,h2] at hf
    have hh := minimal_of_pieces (P := P) (w := w) (E := Set.univ) i
      (fun {b p} hp _ => by
        rcases hp with ⟨rfl,hs',ht',hp'⟩ | ⟨rfl,hc⟩
        · by_cases he : p = P i
          · left; simp [he]
          · right
            have hl := hw (.inl ⟨(i,p),hs',ht',hp',he⟩)
            simpa [matrix,sub_dotProduct] using hl
        · right
          simpa [matrix] using hw (.inr ⟨p,hc⟩))
      (decompose hf) (fun _ _ => Set.mem_univ _)
    simp only [one_smul, one_mul] at hh
    rcases hh with he|hl
    · exact False.elim (hn (Path.eq_of_uses (hs i) hq.1 h1 h2 (fun e h' => by rwa [← he])))
    simpa [Path.cost_flow] using hl

end UniqueShortestPaths
