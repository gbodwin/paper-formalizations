import PublicGoods.CornerTest
import PublicGoods.PrimalCut
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Junction

theorem rigidity {t : V} (h : 0 ≤ M t) : t = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [M,A,B,C,le_min_iff] at h0 h1 h2
  ext i
  fin_cases i <;> norm_num <;> linarith [h0.1,h0.2.2]

theorem unique {y : V} (hu : game.u a ≤ game.u y) : y = a := by
  apply sub_eq_zero.mp
  apply rigidity
  intro i
  have h := hu i
  have hz : M 0 i = 0 := by fin_cases i <;> norm_num [M,A,B,C]
  simp only [game,u,sub_self,hz] at h
  simp only [Pi.zero_apply]
  linarith

theorem first (c : V) (hc : a ≤ c) (y : V) :
    game.Opt c (game.u a) y ↔ y = a := by
  have h : a ∈ Icc 0 c := ⟨inside.box.1,hc⟩
  have he : 0 ≤ game.gain (game.u a) a := by apply (Finset.le_inf'_iff _ _).mpr;simp
  constructor
  · exact fun ho => unique (fun i => sub_nonneg.mp
      ((he.trans (ho.2 h)).trans (game.gain_le _ y i)))
  rintro rfl
  refine ⟨h,fun z _ => le_trans (le_of_not_gt fun hz => ?_) he⟩
  have hg (i : I) := sub_pos.mp (Economy.gain_lt.mp hz i)
  exact (hg 0).ne (congrArg (fun y => game.u y 0) (unique (fun i => (hg i).le)).symm)

theorem ray_iff (v : V) : v ∈ game.raySet a ↔ v ∈ Icc 0 a ∧ M (-v) ≤ 0 := by
  constructor
  · intro h
    refine ⟨h.1,fun i => ?_⟩
    have hh := h.2 1 ⟨zero_le_one,le_rfl⟩ i
    have hz : M 0 i = 0 := by fin_cases i <;> norm_num [M,A,B,C]
    simp only [game,u,one_smul,sub_right_comm a v a,sub_self,zero_sub,hz] at hh
    simp only [Pi.zero_apply]
    linarith
  rintro ⟨hv,hm⟩
  refine ⟨hv,fun r hr i => ?_⟩
  have hz : M 0 i = 0 := by fin_cases i <;> norm_num [M,A,B,C]
  have h : M (-v) i ≤ 0 := hm i
  have he : a-r • v-a = r • (-v) := by rw [sub_right_comm,sub_self,zero_sub,smul_neg]
  simp only [game,u,he,sub_self,hz,homog _ hr.1]
  linarith [mul_nonpos_of_nonneg_of_nonpos hr.1 h]

def left : V := fun i => if i = 2 then 0 else 1/2
def right : V := fun i => if i = 1 then 0 else 1/2
def mid : V := (1/2 : ℝ) • left + (1/2 : ℝ) • right

theorem ends : left ∈ game.raySet a ∧ right ∈ game.raySet a ∧ mass left = 1 ∧ mass right = 1 := by
  rw [ray_iff,ray_iff]
  norm_num [mass,Fin.sum_univ_three,left,right]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩ <;> intro i <;> fin_cases i <;>
    norm_num [M,A,B,C,a,left,right]

theorem fails : 0 < game.du a (-mid) 0 ∧ mid ∉ game.raySet a := by
  have h : 0 < M (-mid) 0 := by norm_num [mid,left,right,M,A,B,C]
  exact ⟨by rw [du];positivity,fun hm => h.not_ge (((ray_iff _).mp hm).2 0)⟩

theorem nonconvex : ¬ Convex ℝ (game.raySet a ∩ {v | mass v = 1}) := by
  intro h
  exact fails.2 (h (show left ∈ game.raySet a ∩ {v | mass v = 1} from ⟨ends.1,ends.2.2.1⟩)
    (show right ∈ game.raySet a ∩ {v | mass v = 1} from ⟨ends.2.1,ends.2.2.2⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).1

theorem upward {v : V} (hu : 0 ≤ game.du a v) : v = 0 := by
  apply rigidity
  intro i
  have h := hu i
  rw [du] at h
  simp only [Pi.zero_apply] at h ⊢
  linarith

end PublicGoods.Junction
