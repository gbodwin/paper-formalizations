import PublicGoods.Frontier
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Counterexamples

/-- The two rows are affine. The second agent reaches her global maximum
at the all-ones outcome, so preprocessing succeeds. -/
def utility (x : Vec Bool) : Vec Bool :=
  fun i => if i then (x false + 2*x true)/3 else (1 - x false + x true)/2

def two : Economy Bool where
  u := utility
  range := by
    intro x hx
    have h1 : 0 ≤ x false := hx.1 false
    have h2 : 0 ≤ x true := hx.1 true
    have h3 : x false ≤ 1 := hx.2 false
    have h4 : x true ≤ 1 := hx.2 true
    constructor <;> intro i <;> cases i <;> simp [utility] <;> linarith
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    cases i <;> simp [utility] <;> fun_prop
  ext := by
    intro x y _ _ h i he
    cases i
    · have ht : x true < y true := lt_of_le_of_ne (h.le true) fun e =>
        h.ne (funext fun j => by cases j <;> assumption)
      simp [utility]; linarith
    have ht : x false < y false := lt_of_le_of_ne (h.le false) fun e =>
      h.ne (funext fun j => by cases j <;> assumption)
    simp [utility]; linarith
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s _ _ hrs
    cases i <;> simp [utility] <;> linarith

def shift (v : Vec Bool) (i : Bool) :=
  if i then (v false+2*v true)/3 else (-v false+v true)/2
def unitDrop : Vec Bool := fun i => if i then 0 else -1

theorem shift_limit (v : Vec Bool) (i : Bool) :
    Tendsto (fun t : ℝ => (two.u (1+t • v) i - two.u 1 i)/t)
      (𝓝[>] 0) (𝓝 (shift v i)) := by
  apply Tendsto.congr' _ (tendsto_const_nhds (x := shift v i))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  cases i <;> simp [two,utility,shift] <;> field_simp <;> ring

theorem two_pareto : two.Pareto 1 := by
  intro x hx hg
  have hh := hg.le true
  have h1 : x false ≤ 1 := hx.2 false
  have h2 : x true ≤ 1 := hx.2 true
  simp [two,utility] at hh
  apply hg.ne
  have hx' : x = 1 := by ext i; cases i <;> simp <;> linarith
  rw [hx']

theorem two_program3 : two.Opt 1 (two.u 1) 1 := by
  refine ⟨⟨zero_le_one,le_rfl⟩,?_⟩
  intro y hy
  change two.gain (two.u 1) y ≤ two.gain (two.u 1) 1
  apply (two.gain_le _ _ true).trans
  apply le_trans _ (show 0 ≤ two.gain (two.u 1) 1 by
    apply (Finset.le_inf'_iff _ _).mpr; simp)
  have h1 : y false ≤ 1 := hy.2 false
  have h2 : y true ≤ 1 := hy.2 true
  simp [two,utility]; linarith

def normalized := {v : Vec Bool | v ≤ 0 ∧ ∑ i, v i = -1}
def objective (v : Vec Bool) := min (shift v false) (shift v true)

theorem lemma20_normalized_failure :
    unitDrop ∈ normalized ∧ IsMaxOn objective normalized unitDrop ∧
    0 < shift unitDrop false ∧ unitDrop true = 0 := by
  refine ⟨⟨?_,?_⟩,?_,by norm_num [unitDrop,shift],rfl⟩
  · intro i; cases i <;> norm_num [unitDrop]
  · norm_num [unitDrop,Fintype.sum_bool]
  rintro v ⟨hv,he⟩
  change objective v ≤ objective unitDrop
  apply (min_le_right _ _).trans
  rw [Fintype.sum_bool] at he
  have h : v true ≤ 0 := hv true
  norm_num [objective,shift,unitDrop]
  linarith

end PublicGoods.Counterexamples
