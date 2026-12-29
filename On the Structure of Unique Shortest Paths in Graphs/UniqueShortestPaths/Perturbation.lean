import UniqueShortestPaths.Flow
import UniqueShortestPaths.Segments

/-! Printed p. 1. Perturbation in a finite graph. For each reachable
pair we assume the usual well-posed setting of nonnegative cycle costs.
Strict inequalities between simple routes are preserved. -/
noncomputable section
namespace UniqueShortestPaths.Perturbation
open Set
open scoped Classical
variable {V : Type*} [Fintype V]

theorem continuous_price (x : Vector V) : Continuous fun w => x ⬝ᵥ w :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem avoid (S : Set (Vector V)) (hs : S.Finite) (hn : 0 ∉ S)
    (U : Set (Vector V)) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ w ∈ U, ∀ x ∈ S, x ⬝ᵥ w ≠ 0 := by
  induction S,hs using Set.Finite.induction_on generalizing U with
  | empty =>
    obtain ⟨w,h⟩ := hu
    exact ⟨w,h,by simp⟩
  | @insert x S _ _ ih =>
    have hx : x ≠ 0 := fun h => hn (Or.inl h.symm)
    let W := {w | x ⬝ᵥ w ≠ 0}
    have hw : IsOpen W := isOpen_ne_fun (continuous_price x) continuous_const
    have h : (U ∩ W).Nonempty := by
      obtain ⟨w,h⟩ := hu
      by_cases he : x ⬝ᵥ w = 0
      · obtain ⟨e,he'⟩ := Function.ne_iff.mp hx
        let z : ℝ → Vector V := fun t => w + t • (Pi.single e (1 : ℝ) : Vector V)
        have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
        obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (ho.preimage hz) 0 (by simpa [z] using h)
        refine ⟨z (r/2),hb (show r/2 ∈ Metric.ball (0 : ℝ) r by
          rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith),?_⟩
        change x ⬝ᵥ z (r/2) ≠ 0
        unfold z
        rw [dotProduct_add,he,zero_add,dotProduct_smul,smul_eq_mul]
        exact mul_ne_zero (by linarith) (by simpa [dotProduct,Pi.single_apply] using he')
      exact ⟨w,h,he⟩
    obtain ⟨w,⟨hu,hw⟩,h'⟩ := ih (fun h => hn (.inr h)) _ (ho.inter hw) h
    refine ⟨w,hu,?_⟩
    rintro a (rfl|ha)
    · exact hw
    exact h' _ ha

abbrev Route (V : Type*) := {p : Path V // p.Simple}

theorem perturb (w : Vector V) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : Vector V, (∀ e, w e < z e ∧ z e < w e + ε) ∧
    (∀ p q : Path V, p.Simple → q.Simple → p.cost w < q.cost w → p.cost z < q.cost z) ∧
    ∀ p q : Path V, p.Simple → Competes p q → p.cost z ≠ q.cost z := by
  let D := Set.range fun j : Route V × Route V => j.1.val.flow - j.2.val.flow
  have hd : D.Finite := Set.finite_range _
  let R := {x ∈ D | 0 < x ⬝ᵥ w}
  let W := ⋂ i : R, {z | 0 < i.val ⬝ᵥ z}
  have hr : R.Finite := hd.subset (fun _ h => h.1)
  let _ : Finite R := hr
  have ho : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_price _)
  let z (t : ℝ) : Vector V := fun e => w e + t
  have hzc : Continuous z := continuous_pi fun _ => continuous_const.add continuous_id
  obtain ⟨r,hr',hb⟩ := Metric.isOpen_iff.mp (ho.preimage hzc) 0 (by
    change z 0 ∈ W
    rw [show z 0 = w by ext; simp [z]]
    exact Set.mem_iInter.mpr fun i => i.property.2)
  let t := min r ε / 2
  have ht : 0 < t := half_pos (lt_min hr' hε)
  have ht' := half_lt_self (lt_min hr' hε)
  let U := ⋂ e, {u : Vector V | w e < u e ∧ u e < w e + ε}
  have hu : IsOpen U := isOpen_iInter_of_finite fun e =>
    (isOpen_lt continuous_const (continuous_apply e)).inter (isOpen_lt (continuous_apply e) continuous_const)
  have hn : (U ∩ W).Nonempty := by
    refine ⟨z t,Set.mem_iInter.mpr fun e => ?_,hb (show t ∈ Metric.ball (0 : ℝ) r by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]; exact ht'.trans_le (min_le_left _ _))⟩
    exact ⟨lt_add_of_pos_right _ ht,add_lt_add_right (ht'.trans_le (min_le_right _ _)) _⟩
  obtain ⟨u,⟨hu',hw⟩,ha⟩ := avoid (D \ {0}) (hd.sdiff) (by simp) _ (hu.inter ho) hn
  refine ⟨u,Set.mem_iInter.mp hu',?_,?_⟩
  · intro p q hp hq h
    rw [Path.cost_flow,Path.cost_flow] at h ⊢
    have hi : q.flow - p.flow ∈ R := ⟨⟨(⟨q,hq⟩,⟨p,hp⟩),rfl⟩,by rwa [sub_dotProduct,sub_pos]⟩
    have hh : 0 < (q.flow - p.flow) ⬝ᵥ u := Set.mem_iInter.mp hw ⟨_,hi⟩
    rwa [sub_dotProduct,sub_pos] at hh
  · intro p q hp h
    have ne : p.flow ≠ q.flow := by
      intro e
      exact h.2.2.2 (Path.eq_of_uses hp (Path.simple_proper h.2.2.1) h.1 h.2.1
        (fun _ he => by rwa [e]))
    have hh := ha (p.flow - q.flow) ⟨⟨(⟨p,hp⟩,⟨q,h.2.2.1⟩),rfl⟩,sub_ne_zero.mpr ne⟩
    rwa [Path.cost_flow,Path.cost_flow,← sub_ne_zero,← sub_dotProduct]

/-- The same prices work simultaneously for every reachable pair.
An unreachable pair has no prescribed optimum. -/
theorem unique (E : Set (Arc V)) (w : Vector V) (ε : ℝ) (hε : 0 < ε)
    (hc : ∀ c : Path V, c.Circuit → c.Walk E → 0 ≤ c.cost w) :
    ∃ z : Vector V, (∀ e, w e < z e ∧ z e < w e + ε) ∧
      ∀ r : Path V, r.Walk E → ∃ p : Path V, p.source = r.source ∧
        p.target = r.target ∧ p.Optimal E z ∧
        ∀ q : Path V, q.Simple → q.Walk E → q.source = r.source →
          q.target = r.target → p.cost w ≤ q.cost w := by
  obtain ⟨z,hz,hpres,hne⟩ := perturb w ε hε
  refine ⟨z,hz,fun r hr => ?_⟩
  let A := {q : Path V | q.Simple ∧ q.Walk E ∧ q.source = r.source ∧ q.target = r.target}
  have hf : A.Finite := (Set.finite_range (fun p : Route V => p.val)).subset
    (fun a h => ⟨⟨a,h.1⟩,rfl⟩)
  obtain ⟨q,hs,ht,hq,hu⟩ := (walk_flow r).reach zero_lt_one
  have ha : q ∈ A := ⟨hq,⟨Path.simple_proper hq,fun e he => hr.2 e (hu e he)⟩,hs,ht⟩
  obtain ⟨p,hp',hm'⟩ := Finset.exists_min_image hf.toFinset (fun q => q.cost z) ⟨_,hf.mem_toFinset.mpr ha⟩
  have hp := hf.mem_toFinset.mp hp'
  have hm (a) (ha : a ∈ A) : p.cost z ≤ a.cost z := hm' a (hf.mem_toFinset.mpr ha)
  obtain ⟨hs,hw,h₁,h₂⟩ := hp
  refine ⟨p,h₁,h₂,⟨hw,?_⟩,?_⟩
  · intro a hwa ha hb hn
    have hh := walk_flow a
    rw [ha,hb] at hh
    have hmin := minimal_of_pieces (P := fun _ : Unit => p) (w := z) (E := E) ()
      (fun {b c} hp hu => by
        rcases hp with ⟨rfl,hu₁,hu₂,hs'⟩ | ⟨rfl,hc'⟩
        · by_cases he : c = p
          · left; simp [he]
          right
          have hlt := (hm c ⟨hs',⟨Path.simple_proper hs',hu⟩,hu₁.trans h₁,hu₂.trans h₂⟩).lt_of_ne
            (hne p c hs ⟨hu₁,hu₂,hs',he⟩)
          simpa [Path.cost_flow] using hlt
        · right
          obtain ⟨x,l,rfl,hx,ht',hl⟩ := hc'
          let c := Path.step x l
          have hn := hc c ⟨x,l,rfl,hx,ht',hl⟩ ⟨⟨hx,Path.simple_proper hl⟩,hu⟩
          rw [Path.cost_flow] at hn
          rw [zero_mul]
          apply lt_of_le_of_lt hn
          exact Finset.sum_lt_sum (fun e _ => mul_le_mul_of_nonneg_left (hz e).1.le (c.nonneg e))
            ⟨⟨(x,l.source),hx⟩,Finset.mem_univ _,mul_lt_mul_of_pos_left
              (hz _).1 (Path.flow_head hx)⟩) (decompose hh) hwa.2
    simp only [one_smul,one_mul] at hmin
    rcases hmin with he|hlt
    · exact (hn (Path.eq_of_uses hs hwa.1 ha hb (fun e h => by rwa [← he]))).elim
    simpa [Path.cost_flow] using hlt
  intro a hsa hwa ha hb
  exact le_of_not_gt fun hlt => (hpres a p hsa hs hlt).not_ge (hm a ⟨hsa,hwa,ha,hb⟩)

end UniqueShortestPaths.Perturbation
end
