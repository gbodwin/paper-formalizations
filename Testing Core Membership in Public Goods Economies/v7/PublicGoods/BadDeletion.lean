import PublicGoods.Edges
import PublicGoods.ProgramFour
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Counterexamples
open Economy

def badU (x : Vec Bool) : Vec Bool := fun i =>
  if i then (x false + 2*x true)/3 else (4 - (3*x false-1)^2 + 3*x true)/7

def bad : Economy Bool where
  u := badU
  range := by
    intro x hx
    have h0 : 0 ≤ x false := hx.1 false
    have h1 : 0 ≤ x true := hx.1 true
    have h2 : x false ≤ 1 := hx.2 false
    have h3 : x true ≤ 1 := hx.2 true
    have hq := mul_nonneg (show 0 ≤ 3*x false+1 by linarith) (show 0 ≤ 1-x false by linarith)
    constructor <;> intro i <;> cases i <;> simp [badU] <;> linarith [sq_nonneg (3*x false-1)]
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    cases i <;> simp [badU] <;> fun_prop
  ext := by
    intro x y _ _ h i he
    have ht : x (!i) < y (!i) := lt_of_le_of_ne (h.le _) fun e =>
      h.ne (funext fun j => by cases i <;> cases j <;> first | exact he | exact e)
    cases i <;> simp [badU] at ht ⊢ <;> rw [he] <;> linarith
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs he
    have hq := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (x false - y false))
    have hh : s = 1-r := by linarith
    cases i <;> simp [badU] <;> rw [hh] at hq ⊢ <;> linarith

def slopeB (v : Vec Bool) : Vec Bool := fun i =>
  if i then (v false + 2*v true)/3 else (-12*v false + 3*v true)/7

theorem bad_limit (v : Vec Bool) (i : Bool) :
    Tendsto (fun t : ℝ => (bad.u (1+t • v) i - bad.u 1 i)/t)
      (𝓝[>] 0) (𝓝 (slopeB v i)) := by
  let f (t : ℝ) := if i then slopeB v i else slopeB v i - 9*t*(v false)^2/7
  have hf : Continuous f := by cases i <;> simp [f] <;> fun_prop
  have he : f 0 = slopeB v i := by simp [f]
  rw [← he]
  apply Tendsto.congr' _ hf.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  cases i <;> simp [bad,badU,slopeB,f] <;> field_simp <;> ring

theorem bad_max {x : Vec Bool} (hx : x ∈ Box) (h : bad.u 1 true ≤ bad.u x true) : x = 1 := by
  have h1 : x false ≤ 1 := hx.2 false
  have h2 : x true ≤ 1 := hx.2 true
  simp [bad,badU] at h
  ext i; cases i <;> simp <;> linarith

theorem bad_pareto : bad.Pareto 1 := by
  intro x hx hg
  exact hg.ne (congrArg bad.u (bad_max hx (hg.le true)).symm)

theorem bad_program3 : bad.Opt 1 (bad.u 1) 1 ∧ ∀ y, bad.Opt 1 (bad.u 1) y → y = 1 := by
  have hz : 0 ≤ bad.gain (bad.u 1) 1 := by apply (Finset.le_inf'_iff _ _).mpr; simp
  constructor
  · refine ⟨⟨zero_le_one,le_rfl⟩,?_⟩
    intro y hy
    apply (bad.gain_le _ _ true).trans
    apply le_trans _ hz
    have h1 : y false ≤ 1 := hy.2 false
    have h2 : y true ≤ 1 := hy.2 true
    simp [bad,badU]; linarith
  intro y hy
  exact bad_max hy.1 (sub_nonneg.mp ((hz.trans (hy.2 ⟨zero_le_one,le_rfl⟩)).trans
    (bad.gain_le _ _ true)))

def valueB (v : Vec Bool) := min (slopeB v false) (slopeB v true)

theorem bad_program4 :
    unitDrop ∈ normalized ∧ IsMaxOn valueB normalized unitDrop ∧
    ∀ v ∈ normalized, IsMaxOn valueB normalized v → v = unitDrop := by
  have hu := lemma20_normalized_failure.1
  have le (v : Vec Bool) (hv : v ∈ normalized) :
      valueB v ≤ valueB unitDrop + v true/3 := by
    apply (min_le_right _ _).trans
    have he := hv.2
    rw [Fintype.sum_bool] at he
    norm_num [valueB,slopeB,unitDrop]
    linarith
  refine ⟨hu,fun v hv => (le v hv).trans (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (hv.1 true) (by norm_num))),?_⟩
  intro v hv hm
  have hh : valueB unitDrop ≤ valueB v := hm hu
  have he := hv.2
  rw [Fintype.sum_bool] at he
  have ht : v true ≤ 0 := hv.1 true
  ext i; cases i <;> simp [unitDrop] <;> linarith [le v hv]

theorem unsafe_first_hit :
    bad.u 0 ≤ bad.u 1 ∧ 0 < slopeB unitDrop false ∧
    bad.Blocks 1 {false} (edge (1/3) 0) ∧ 0 < edge (1/3) 0 false ∧
    ∀ C b, bad.Blocks 1 C b → b false ≠ 0 := by
  refine ⟨?_,by norm_num [slopeB,unitDrop],?_,by norm_num [edge],?_⟩
  · intro i; cases i <;> norm_num [bad,badU]
  · refine ⟨singleton_nonempty _,edge_box (by norm_num) (by norm_num),?_,?_⟩
    · intro i hi; cases i <;> simp_all [edge]
    simp [bad,badU,edge]
    norm_num
  intro C b hb he
  have hn : true ∉ C := fun ht => (hb.2.2.2 true ht).ne
    (congrArg (fun z => bad.u z true) (bad_max hb.2.1 (hb.2.2.2 true ht).le).symm)
  obtain ⟨i,hi⟩ := hb.1
  cases i with
  | true => exact hn hi
  | false =>
    have hh := hb.2.2.2 false hi
    norm_num [bad,badU,he,hb.2.2.1 true hn] at hh

end PublicGoods.Counterexamples

