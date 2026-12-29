import PublicGoods.Frontier
import PublicGoods.Projection
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.SecondRound
abbrev A := Fin 3
abbrev V := Vec A
def linear (x : V) (i : A) := (3 + mass x - 3*x i)/5
def extra (x : V) := (mass x + 4*x 2)/5
def u (x : V) (i : A) := if i = 0 then min (linear x i) (extra x) else linear x i

theorem mass3 (x : V) : mass x = x 0 + x 1 + x 2 := by simp [mass,Fin.sum_univ_three]

def game : Economy A where
  u := u
  range := by
    intro x hx
    have hb : ∀ i, 0 ≤ x i := hx.1
    have hc : ∀ i, x i ≤ 1 := hx.2
    have ht (i : A) : 0 ≤ linear x i ∧ linear x i ≤ 1 := by
      unfold linear
      rw [mass3]
      fin_cases i <;> norm_num <;> constructor <;>
        linarith [hb 0,hb 1,hb 2,hc 0,hc 1,hc 2]
    have he : 0 ≤ extra x := by unfold extra; rw [mass3]; linarith [hb 0,hb 1,hb 2]
    constructor <;> intro i
    · change 0 ≤ u x i
      unfold u; split
      · exact le_min (ht i).1 he
      exact (ht i).1
    change u x i ≤ 1
    unfold u; split
    · exact (min_le_left _ _).trans (ht i).2
    exact (ht i).2
  cont := by
    apply Continuous.continuousOn
    apply continuous_pi
    intro i
    have hl : Continuous fun x => linear x i := by
      simp only [linear,mass3]; fun_prop
    by_cases hi : i = 0
    · subst i; simp only [u,↓reduceIte]
      exact hl.min (by unfold extra; simp only [mass3]; fun_prop)
    simpa only [u,hi,↓reduceIte] using hl
  ext := by
    intro x y _ _ h i hi
    have hl : linear x i < linear y i := by unfold linear; linarith [mass_strict h]
    have he : extra x < extra y := by unfold extra; linarith [mass_strict h,h.le 2]
    unfold u
    by_cases hz : i = 0
    · subst i; simp only [↓reduceIte]
      exact lt_min ((min_le_left _ _).trans_lt hl) ((min_le_right _ _).trans_lt he)
    simpa only [hz,↓reduceIte] using hl
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs he
    have hl : r*linear x i + s*linear y i = linear (r • x + s • y) i := by
      simp only [linear,mass3,Pi.add_apply,Pi.smul_apply,smul_eq_mul];linarith
    have hf : r*extra x + s*extra y = extra (r • x + s • y) := by
      simp only [extra,mass3,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    simp only [u,smul_eq_mul]
    split
    · apply le_min
      · rw [← hl]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
      rw [← hf]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
    exact hl.le

def a : V := fun _ => 1/2
theorem inside : Inside a := fun _ => by norm_num [a]
theorem pay (i : A) : game.u a i = 3/5 := by
  fin_cases i <;> norm_num [game,u,linear,extra,a,mass3]
theorem bound (x : V) (i : A) : game.u x i ≤ linear x i := by
  change u x i ≤ _
  unfold u;split
  · exact min_le_left _ _
  exact le_rfl

theorem pareto : game.Pareto a := by
  intro x _ hx
  have hs (i : A) := bound x i
  have hg (i : A) := hx.le i
  simp only [linear,mass3,pay] at hs hg
  apply hx.not_ge
  intro i
  rw [pay]
  fin_cases i <;> norm_num <;> linarith [hs 0,hs 1,hs 2,hg 0,hg 1,hg 2]

theorem first : game.Opt a (game.u a) a := by
  refine ⟨⟨inside.box.1,le_rfl⟩,?_⟩
  intro x hx
  have h : 0 ≤ game.gain (game.u a) a := by
    apply (Finset.le_inf'_iff _ _).mpr; simp
  refine le_trans (le_of_not_gt fun hg => ?_) h
  exact pareto.weak x ⟨hx.1,hx.2.trans inside.box.2⟩
    (fun i => sub_pos.mp (Economy.gain_lt.mp hg i))

theorem slope (v : V) (i : A) : game.du a v i = (mass v - 3*v i)/5 := by
  apply tendsto_nhds_unique (game.du_limit inside v i)
  apply Tendsto.congr' _ (tendsto_const_nhds (x := (mass v - 3*v i)/5))
  have hc : Continuous (fun t : ℝ => extra (a + t • v) - linear (a + t • v) i) := by
    simp only [extra,linear,mass3,a,Pi.add_apply,Pi.smul_apply,smul_eq_mul];fun_prop
  have he := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually
    (lt_mem_nhds (show 0 < extra (a + (0:ℝ) • v) - linear (a + (0:ℝ) • v) i by
      norm_num [extra,linear,mass3,a]))
  filter_upwards [self_mem_nhdsWithin,he] with t ht hh
  have hp : 0 < t := ht
  have hu : game.u (a + t • v) i = linear (a + t • v) i := by
    change u _ _ = _
    simp only [u,min_eq_left (sub_pos.mp hh).le,ite_self]
  rw [hu,pay]
  simp only [linear,mass3,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a]
  field_simp
  ring

def objective (v : V) := Finset.univ.inf' Finset.univ_nonempty (game.du a v)
def equal (s : ℝ) : V := fun _ => s/3
def feasible (s : ℝ) := {v : V | mass v = s ∧ ∀ i, 0 ≤ s*v i}

theorem optimizer (s : ℝ) :
    equal s ∈ feasible s ∧ objective (equal s) = 0 ∧ IsMaxOn objective (feasible s) (equal s) ∧
    ∀ v ∈ feasible s, 0 ≤ objective v → v = equal s := by
  have hz : ∀ i, game.du a (equal s) i = 0 := fun i => by rw [slope,mass3];unfold equal;ring
  have he : objective (equal s) = 0 := by
    unfold objective
    rw [funext hz]
    simp
  have h (v : V) (i : A) : objective v ≤ (mass v - 3*v i)/5 := by
    rw [← slope];exact Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨⟨by rw [mass3]; unfold equal;ring,fun i => by unfold equal; nlinarith [sq_nonneg s]⟩,
    he,?_,?_⟩
  · intro v _
    change objective v ≤ objective (equal s)
    rw [he]
    have hv := mass3 v
    linarith [h v 0,h v 1,h v 2]
  intro v hv hm
  have hl : mass v = s := hv.1
  ext i
  unfold equal
  fin_cases i <;> norm_num <;> linarith [mass3 v,h v 0,h v 1,h v 2]

theorem both_hit_rules :
    (∀ i, equal (-1) i < 0) ∧
    (∀ i, a 2 / equal (-1) 2 ≤ a i / equal (-1) i) ∧
    (∀ i, a 2 / -equal (-1) 2 ≤ a i / -equal (-1) i) ∧
    (Finset.univ : Finset A).erase 2 = {0,1} := by
  exact ⟨fun _ => by norm_num [equal],fun _ => le_rfl,fun _ => le_rfl,by decide⟩

end PublicGoods.SecondRound
