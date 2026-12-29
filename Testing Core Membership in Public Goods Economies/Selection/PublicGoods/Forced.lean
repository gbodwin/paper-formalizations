import PublicGoods.Mixed
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.AllDrops

/-- A proper coalition loses at its largest weight. -/
theorem stable : game.Core a := by
  intro C x hb
  by_cases hall : ∀ i, i ∈ C
  · exact pareto.weak x hb.2.1 (fun i => hb.2.2.2 i (hall i))
  obtain ⟨j,hj⟩ := not_forall.mp hall
  obtain ⟨i,hi,hm⟩ := C.toFinite.exists_maximalFor k C hb.1
  have hle (l : A) : k l*x l ≤ k i := by
    by_cases hh : l ∈ C
    · apply (mul_le_of_le_one_right (by linarith [(bounds l).1] : 0 ≤ k l) (hb.2.1.2 l)).trans
      exact le_of_not_gt fun hg => hg.not_ge (hm hh hg.le)
    rw [hb.2.2.1 l hh,mul_zero];linarith [(bounds i).1]
  have hz := hb.2.2.1 j hj
  have ht : total x ≤ 2*k i := by
    have he : total x = k 0*x 0 + k 1*x 1 + k 2*x 2 := by norm_num [total,k]
    rw [he]
    fin_cases j <;> norm_num at hz <;> rw [hz,mul_zero] <;> linarith [hle 0,hle 1,hle 2]
  have hu := hb.2.2.2 i hi
  rw [baseline,missing hb.2.1 hz] at hu
  unfold common penalty at hu
  linarith [(bounds i).1,sq_nonneg (x 2-1/32)]

def rate (v : V) (i : A) := (total v - 3*k i*v i)/80

theorem slope (v : V) (i : A) : game.du a v i = rate v i := by
  apply tendsto_nhds_unique (game.du_limit inside v i)
  have hc : Continuous fun t : ℝ => (a+t • v) i - barrier (a+t • v) := by
    simp only [barrier,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; fun_prop
  have he := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually
    (lt_mem_nhds (show 0 < (a+(0:ℝ) • v) i - barrier (a+(0:ℝ) • v) by
      norm_num [barrier,a]))
  have cg : Continuous (fun t : ℝ => rate v i - t*(v 2)^2/320) := by fun_prop
  have ht : Tendsto (fun t : ℝ => rate v i - t*(v 2)^2/320) (𝓝[>] 0) (𝓝 (rate v i)) :=
    by simpa using (cg.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,he] with t hp hh
  have hpos : 0 < t := hp
  rw [baseline]
  change _ = (u (a+t • v) i - _)/t
  rw [u,bill,max_eq_left (sub_pos.mp hh).le]
  simp only [rate,common,total,penalty,a,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def ray (s : ℝ) : V := fun i => if i = 0 then s/21 else if i = 1 then 4*s/21 else 16*s/21
def feasible (s : ℝ) := {v : V | mass v = s ∧ ∀ i, 0 ≤ s*v i}
def objective (v : V) := Finset.univ.inf' Finset.univ_nonempty (game.du a v)

theorem optimizer (s : ℝ) :
    ray s ∈ feasible s ∧ objective (ray s) = 0 ∧ IsMaxOn objective (feasible s) (ray s) ∧
    ∀ v ∈ feasible s, 0 ≤ objective v → v = ray s := by
  have hz (i : A) : game.du a (ray s) i = 0 := by
    rw [slope]
    fin_cases i <;> norm_num [rate,k,ray,total] <;> ring
  have he : objective (ray s) = 0 := by
    unfold objective;rw [funext hz];simp
  have h (v : V) (i : A) : objective v ≤ rate v i := by
    rw [← slope];exact Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨⟨by norm_num [mass,Fin.sum_univ_three,ray];ring,fun i => ?_⟩,he,?_,?_⟩
  · fin_cases i <;> norm_num [ray] <;> nlinarith [sq_nonneg s]
  · intro v _
    change objective v ≤ objective (ray s)
    rw [he]
    have h0 := h v 0
    have h1 := h v 1
    have h2 := h v 2
    norm_num [rate,k,total] at h0 h1 h2
    linarith
  intro v hv hg
  have hm : mass v = s := hv.1
  have h0 := h v 0
  have h1 := h v 1
  have h2 := h v 2
  norm_num [rate,k,total,mass,Fin.sum_univ_three] at h0 h1 h2 hm
  ext i
  fin_cases i <;> norm_num [ray] <;> linarith

theorem different_hits :
    (∀ i, ray (-1) i < 0) ∧
    (∀ i : A, i ≠ 0 → a 0 / ray (-1) 0 < a i / ray (-1) i) ∧
    (∀ i : A, i ≠ 2 → a 2 / -ray (-1) 2 < a i / -ray (-1) i) := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> norm_num [ray,a]

end PublicGoods.AllDrops
