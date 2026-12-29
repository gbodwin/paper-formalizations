import PublicGoods.ThreeBlock
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Counterexamples.Trap

def winning : V := fun i => if i = 0 then -6/15 else if i = 1 then -4/15 else -5/15
def slope (v : V) : V := fun i =>
  if i = 0 then (-12*v 0+4*v 1+v 2)/9 else
  if i = 1 then (-12*v 1+4*v 0+v 2)/9 else (mass v + kink v)/18
def objective (v : V) := min (slope v 0) (min (slope v 1) (slope v 2))
def domain := {v : V | v ≤ 0 ∧ mass v = -1}

theorem kink_scale (v : V) {t : ℝ} (ht : 0 < t) : kink (t • v) = t*kink v := by
  have he (x y : ℝ) : min (t*x) (t*y) = t*(min x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h ht.le)]
    rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h ht.le)]
  simp only [kink,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm 10 t,mul_left_comm 15 t,mul_left_comm 12 t,he,he]

theorem slope_limit (v : V) (i : Fin 3) :
    Tendsto (fun t : ℝ => (game.u (1+t • v) i - game.u 1 i)/t)
      (𝓝[>] 0) (𝓝 (slope v i)) := by
  let f (t : ℝ) := if i = 2 then slope v i else slope v i - t*(v i)^2
  have hf : Continuous f := by unfold f; split <;> fun_prop
  have he : f 0 = slope v i := by simp [f]
  rw [← he]
  apply Tendsto.congr' _ hf.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  fin_cases i
  · norm_num [game,pay,pair,slope,f]; field_simp; ring
  · norm_num [game,pay,pair,slope,f]; field_simp; ring
  have hz : kink 0 = 0 := by norm_num [kink]
  norm_num [game,pay,slope,f,kink_scale v hp,hz,mass,Fin.sum_univ_three]
  field_simp
  ring

theorem value : objective winning = -5/18 ∧ 0 < slope winning 0 ∧ 0 < slope winning 1 := by
  norm_num [objective,slope,winning,kink,mass,Fin.sum_univ_three]

theorem unique :
    winning ∈ domain ∧ IsMaxOn objective domain winning ∧
    ∀ v ∈ domain, IsMaxOn objective domain v → v = winning := by
  have hw : winning ∈ domain := by
    constructor
    · intro i; fin_cases i <;> norm_num [winning]
    norm_num [mass,winning,Fin.sum_univ_three]
  have bound (v : V) (hv : v ∈ domain) :
      objective v ≤ (-1+kink v)/18 := by
    apply ((min_le_right _ _).trans (min_le_right _ _)).trans
    norm_num [slope,hv.2]
  have hk (v : V) (hv : v ∈ domain) : v 0+v 1+v 2 = -1 := by
    simpa [mass,Fin.sum_univ_three] using hv.2
  refine ⟨hw,?_,?_⟩
  · intro v hv
    change objective v ≤ objective winning
    obtain ⟨h0,h1,h2⟩ := kink_upper v
    linarith [bound v hv,hk v hv,value.1]
  intro v hv hm
  have hl : objective winning ≤ objective v := hm hw
  obtain ⟨h0,h1,h2⟩ := kink_upper v
  ext i; fin_cases i <;> norm_num [winning] <;> linarith [bound v hv,hk v hv,value.1]

theorem both_rules :
    (∀ i, winning i < 0) ∧
    (∀ i, i ≠ 1 → 1 / winning 1 < 1 / winning i) ∧
    (∀ i, i ≠ 0 → -1 / winning 0 < -1 / winning i) ∧
    (1 : V) + (-1 / winning 0) • winning ∈ Box ∧
    ((1 : V) + (-1 / winning 0) • winning) 0 = 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [winning]
  · intro i; fin_cases i <;> norm_num [winning]
  · intro i; fin_cases i <;> norm_num [winning]
  · constructor <;> intro i <;> fin_cases i <;> norm_num [winning]
  norm_num [winning]

end PublicGoods.Counterexamples.Trap

