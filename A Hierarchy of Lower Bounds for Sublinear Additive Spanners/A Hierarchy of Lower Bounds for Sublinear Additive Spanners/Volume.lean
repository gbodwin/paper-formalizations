import RandomLanes
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Finset
open scoped Classical
noncomputable section
namespace Lanes
variable {T m W : ℕ}
theorem labels (ht : 1 ≤ T) :
    Fintype.card (Label T) ≤ 5 * D T * D T := by
  have hp : 1 ≤ P T := Nat.one_le_iff_ne_zero.mpr (by unfold P;positivity)
  have h : P T ≤ D T := Nat.le_mul_of_pos_right _ ht
  simp only [Label,S,I,H,J,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [show P T*T = D T from rfl]
  have := Nat.mul_le_mul_left (D T) (show P T+1+D T ≤ 3*D T by omega)
  nlinarith

theorem local_card (ht : 1 ≤ T) (s : S T) (W : ℕ) :
    (localSet s W).card ≤ 5 * D T * W := by
  have hp : 1 ≤ P T := Nat.one_le_iff_ne_zero.mpr (by unfold P;positivity)
  have h : P T ≤ D T := Nat.le_mul_of_pos_right _ ht
  unfold localSet
  refine le_trans (card_union_le _ _) (le_trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le) ?_)
  simp only [card_univ,I,H,J,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [show P T*T = D T from rfl,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def M (m : ℕ) := 8*(Fintype.card (Core (m^3))+m)
def width (m : ℕ) := 32*(m*M m)
def q1 (m : ℕ) : ℝ := 1/(M m:ℝ)
def promote (m : ℕ) : ℝ := 1/(2048*(D (m^3):ℝ)*m)
abbrev World (m : ℕ) := V (m^3) (width m)

theorem base (hm : 2 ≤ m) : (2:ℝ) ≤ m ∧ (m:ℝ) ≤ M m ∧ (1:ℝ) ≤ D (m^3) := by
  have ht : 1 ≤ m^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h : 1 ≤ D (m^3) := Nat.one_le_iff_ne_zero.mpr (by unfold D P;positivity)
  refine ⟨by exact_mod_cast hm,?_,by exact_mod_cast h⟩
  exact_mod_cast (show m ≤ M m by unfold M;omega)

theorem rates (hm : 2 ≤ m) :
    Rates (q1 m) (promote m) ∧ (q1 m)*m ≤ 1 ∧ promote m*m ≤ 1 := by
  obtain ⟨a,b,c⟩ := base hm
  have hm' : (0:ℝ) < m := by linarith
  have hM : (0:ℝ) < M m := by linarith
  have hD : (0:ℝ) < D (m^3) := by linarith
  have hq : 0 < q1 m := by unfold q1; positivity
  have hp : 0 < promote m := by unfold promote; positivity
  have g : (q1 m)*m ≤ 1 := by
    rw [q1,div_mul_eq_mul_div]
    exact (div_le_iff₀ hM).mpr (by linarith)
  have j : promote m*m ≤ 1 := by
    rw [promote,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  exact ⟨⟨hq,by nlinarith,hp,by nlinarith⟩,g,j⟩

theorem no_core (hm : 2 ≤ m) : (Fintype.card (Core (m^3)) : ℝ)*q1 m ≤ 1/8 := by
  have g := base hm
  have hM : (0:ℝ) < M m := by linarith [g.1,g.2.1]
  rw [q1,← mul_div_assoc]
  apply (div_le_iff₀ hM).mpr
  unfold M
  push_cast
  linarith

theorem no_empty (hm : 2 ≤ m) :
    (Fintype.card (Label (m^3)):ℝ)*(1-q1 m)^width m ≤ 1/8 := by
  obtain ⟨a,b,c⟩ := base hm
  have hM : (0:ℝ) < M m := by linarith
  obtain ⟨r,_,_⟩ := rates hm
  have bound : (m:ℝ)*(1-q1 m)^(m*M m) ≤ 1 := by
    have u := one_add_mul_le_pow (show (-2:ℝ) ≤ q1 m by linarith [r.q0]) (m*M m)
    have eq : (↑(m*M m:ℕ):ℝ)*q1 m = m := by rw [Nat.cast_mul,q1];field_simp
    rw [eq] at u
    apply le_trans (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ (1+q1 m)^(m*M m)
      by linarith) (pow_nonneg (sub_nonneg.mpr r.q1) _))
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith [r.q0]) (sub_nonneg.mpr r.q1)) (by linarith only [sq_nonneg (q1 m)])
  have lo : (40:ℝ) ≤ (m:ℝ)^14 :=
    le_trans (by norm_num : (40:ℝ) ≤ 2^14) (pow_le_pow_left₀ (by norm_num) a _)
  have hl : (8:ℝ)*Fintype.card (Label (m^3)) ≤ (m:ℝ)^32 := by
    have e := Nat.cast_le (α := ℝ) |>.mpr (labels (show 1 ≤ m^3 from
      Nat.one_le_iff_ne_zero.mpr (by positivity)))
    unfold D P at e
    push_cast at e
    calc
      _ ≤ 8*(5*((m:ℝ)^3*m^3*m^3)*(m^3*m^3*m^3)) := mul_le_mul_of_nonneg_left e (by norm_num)
      _ = 40*(m:ℝ)^18 := by ring
      _ ≤ (m:ℝ)^14*m^18 := mul_le_mul_of_nonneg_right lo (by positivity)
      _ = _ := by ring
  have pow := pow_le_one₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr r.q1) _)) bound (n := 32)
  rw [mul_pow,← pow_mul, Nat.mul_comm _ 32] at pow
  unfold width
  linarith only [pow,mul_le_mul_of_nonneg_right hl (pow_nonneg (sub_nonneg.mpr r.q1) (32*(m*M m)))]

theorem no_promotion (hm : 2 ≤ m) (s : S (m^3)) :
    ((localSet s (width m)).card:ℝ)*(promote m*q1 m) ≤ 1/4 := by
  obtain ⟨a,b,c⟩ := base hm
  have hM : (0:ℝ) < M m := by linarith
  have hm' : (0:ℝ) < m := by linarith
  have hD : (0:ℝ) < D (m^3) := by linarith
  obtain ⟨r,_,_⟩ := rates hm
  have h := (Nat.cast_le (α := ℝ)).mpr (local_card
    (show 1 ≤ m^3 from Nat.one_le_iff_ne_zero.mpr (by positivity)) s (width m))
  apply le_trans (mul_le_mul_of_nonneg_right h (mul_pos r.p0 r.q0).le)
  unfold width promote q1
  push_cast
  field_simp
  norm_num
end Lanes
end
