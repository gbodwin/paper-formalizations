import PublicGoods.Frontier
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Inward
abbrev V := Vec Bool
def value (x : V) : V := fun i =>
  if i then (x false + 1 - x true)/2 else 1 - (1 - x true)^2
def game : Economy Bool where
  u := value
  range := by
    intro x hx
    have h : (1-x true)^2 ≤ 1 := by
      nlinarith [show 0 ≤ x true from hx.1 true,show x true ≤ 1 from hx.2 true]
    constructor <;> intro i <;> cases i <;> simp only [value,Bool.false_eq_true,↓reduceIte,Pi.zero_apply,Pi.one_apply] <;>
      linarith [show 0 ≤ x true from hx.1 true,show x true ≤ 1 from hx.2 true,
        show 0 ≤ x false from hx.1 false,show x false ≤ 1 from hx.2 false,sq_nonneg (1-x true)]
  cont := (continuous_pi fun i => by cases i <;> simp [value] <;> fun_prop).continuousOn
  ext := by
    intro x y _ hy hl i he
    have hn : x (!i) < y (!i) := lt_of_le_of_ne (hl.le _) fun ht =>
      hl.ne (funext fun j => by cases i <;> cases j <;> assumption)
    cases i
    · have ht : x true < y true := hn
      exact sub_lt_sub_left (pow_lt_pow_left₀ (sub_lt_sub_left ht 1)
        (sub_nonneg.mpr (show y true ≤ 1 from hy.2 true)) (by decide : (2:ℕ) ≠ 0)) _
    have ht : x false < y false := hn
    simp [value];linarith
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs he
    cases i
    · have hh := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x true-y true))
      rw [show r = 1-s by linarith] at hh ⊢
      simp [value];linarith
    simp [value];linarith

def rate (v : V) : V := fun i => if i then (v false - v true)/2 else 0

theorem limit (v : V) (i : Bool) :
    Tendsto (fun t : ℝ => (game.u (1+t • v) i - game.u 1 i)/t)
      (𝓝[>] 0) (𝓝 (rate v i)) := by
  cases i
  · have ht : Tendsto (fun t : ℝ => -t * (v true)^2) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => -t * (v true)^2) := by fun_prop
      simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t hh
    have hp : 0 < t := hh
    simp [game,value];field_simp
  apply Tendsto.congr' _ (tendsto_const_nhds (x := rate v true))
  filter_upwards [self_mem_nhdsWithin] with t hh
  have hp : 0 < t := hh
  simp [game,value,rate];field_simp;ring

def v : V := fun i => if i then -2 else -1
def w : V := fun i => if i then -1 else -2

theorem inward_failure :
    (∀ i, v i < 0 ∧ w i < 0) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, (1:V) + t • v ∈ Box ∧ (1:V) + t • w ∈ Box) ∧
    (0 : V) < rate v ∧ rate w ≤ 0 := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · intro i;cases i <;> norm_num [v,w]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
    have hp : 0 < t := ht
    have hu : t < 1/2 := ht'
    constructor <;> constructor <;> intro i <;> cases i <;> norm_num [v,w] <;> linarith
  · intro i;cases i <;> norm_num [rate,v]
  · intro h;have := h true;norm_num [rate,v] at this
  intro i;cases i <;> norm_num [rate,w]
end PublicGoods.Inward
