import PublicGoods.Directional
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Junction
abbrev I := Fin 3
abbrev V := Vec I
def a : V := fun _ => 1/2
def A (t : V) := -15*t 0+20*t 1+t 2
def B (t : V) := -15*t 0+t 1+20*t 2
def C (t : V) := -40*t 0+20*t 1+t 2
def M (t : V) : V := fun i =>
  if i = 0 then min (A t) (min (B t) (C t)) else
  if i = 1 then 10*t 0-10*t 1+t 2 else 10*t 0+t 1-10*t 2
def u (x : V) (i : I) := (50+M (x-a) i)/100

theorem inside : Inside a := fun _ => by norm_num [a]

theorem ub {x : V} (hx : x ∈ Box) : u x ∈ Box := by
  have hl (i : I) : 0 ≤ x i := hx.1 i
  have hu (i : I) : x i ≤ 1 := hx.2 i
  have h (i : I) : -50 ≤ M (x-a) i ∧ M (x-a) i ≤ 50 := by
    fin_cases i <;> norm_num [M,A,B,C,a,le_min_iff,min_le_iff]
    all_goals have := hl 0; have := hl 1; have := hl 2
    all_goals have := hu 0; have := hu 1; have := hu 2
    all_goals first | exact ⟨⟨by linarith,by constructor <;> linarith⟩,Or.inl (by linarith)⟩ | constructor <;> linarith
  constructor <;> intro i <;> simp only [u,Pi.zero_apply,Pi.one_apply] <;> linarith [(h i).1,(h i).2]

theorem ext {x y : V} (h : x < y) (i : I) (he : x i = y i) : u x i < u y i := by
  have hs : x 0+x 1+x 2 < y 0+y 1+y 2 := by
    simpa [mass,Fin.sum_univ_three] using mass_strict h
  unfold u
  apply div_lt_div_of_pos_right (add_lt_add_right _ _) (by norm_num)
  fin_cases i <;> norm_num [M,A,B,C,a] at he ⊢
  · exact ⟨Or.inl (by linarith [h.le 1,h.le 2]), Or.inr (Or.inl (by linarith [h.le 1,h.le 2])), Or.inr (Or.inr (by linarith [h.le 1,h.le 2]))⟩
  all_goals linarith [h.le 0]

theorem conc (i : I) : ConcaveOn ℝ Box (fun y => u y i) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ b c hb hc he
  have hm (z : V) : M z 0 ≤ A z ∧ M z 0 ≤ B z ∧ M z 0 ≤ C z := by
    rw [← le_min_iff,← le_min_iff];exact le_rfl
  have aux (L : V → ℝ) (hl : ∀ z, M z 0 ≤ L z) :
      b*M (x-a) 0 + c*M (y-a) 0 ≤ b*L (x-a)+c*L (y-a) :=
    add_le_add (mul_le_mul_of_nonneg_left (hl _) hb) (mul_le_mul_of_nonneg_left (hl _) hc)
  have h : b*M (x-a) i+c*M (y-a) i ≤ M (b • x+c • y-a) i := by
    fin_cases i
    · change b*M (x-a) 0+c*M (y-a) 0 ≤ min (A (b • x+c • y-a)) (min (B (b • x+c • y-a)) (C (b • x+c • y-a)))
      rw [le_min_iff,le_min_iff]
      refine ⟨(aux A fun z => (hm z).1).trans ?_,(aux B fun z => (hm z).2.1).trans ?_,
        (aux C fun z => (hm z).2.2).trans ?_⟩ <;> simp [A,B,C,a] <;> linarith
    all_goals norm_num [M,a];linarith
  simp only [u,smul_eq_mul]
  linarith

def game : Economy I where
  u := u
  range := fun _ hx => ub hx
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [u,M,A,B,C,a] <;> fun_prop
  ext := fun _ _ h i he => ext h i he
  conc := conc

theorem homog (v : V) {t : ℝ} (ht : 0 ≤ t) (i : I) : M (t • v) i = t*M v i := by
  fin_cases i <;> norm_num [M,A,B,C,mul_min_of_nonneg _ _ ht] <;> ring_nf

theorem du (v : V) (i : I) : game.du a v i = M v i / 100 := by
  apply tendsto_nhds_unique (game.du_limit inside v i)
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := M v i / 100))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have h0 : M 0 i = 0 := by fin_cases i <;> norm_num [M,A,B,C]
  simp only [game,u,add_sub_cancel_left,sub_self,homog v hp.le,h0]
  field_simp
  ring

end PublicGoods.Junction
