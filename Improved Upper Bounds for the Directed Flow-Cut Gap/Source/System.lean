import Source.Records
noncomputable section
namespace Directed.Source
open Finset Witness Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {B ε ρ L A : ℝ}
  {G : V → V → Prop} [DecidableRel G] {h : ℕ}

theorem lemma27 (v : OK G P U w B) (hb : 0 ≤ B) (he : 0 < ε) (hsm : B+ε ≤ 1/4)
    (hh : 4*h*(B+ε) ≤ 1/2) (hh0 : 0<h) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) :
    ∃ T : ↥P → Finset (Tile V h),
      (∀ j : ↥P, Records G U j.val.1 j.val.2 (dist G w j.val) ε (T j)) ∧
      W P U w * ε ≤ ρ * (8*B*Fintype.card (Σ j, ↥(T j))) := by
  choose T u a using fun j => recordBill hh0 he hb hsm hh (v.nn j) (v.cap j)
    (Program.metric_label (v.nn j) (v.far j))
  let z : Weights V := fun j => if hj : j ∈ P then u ⟨j,hj⟩ else w j
  have ez : (fun j : ↥P => z j.val) = u := by funext j; simp [z,j.property]
  have vz : OK G P U z (4*B) := by
    rw [OK,ez]
    exact ⟨fun j => (a j).2.2.1,fun j => (a j).2.2.2.1,fun j => (a j).2.1⟩
  have g := stay.trans (mul_le_mul_of_nonneg_left (m.best _ vz) hr)
  rw [W_eq P U z,ez] at g
  refine ⟨T,fun j => (a j).1, (mul_le_mul_of_nonneg_right g he.le).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [mass,sum_mul,Fintype.card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun j _ => by simpa only [Fintype.card_coe] using (a j).2.2.2.2

theorem quarters_scale (ha : 1 ≤ A) (hl : 32*A ≤ L) (cap : B ≤ A/L) :
    ∃ h : ℕ, 0 < h ∧ L ≤ 32*A*(4*(h:ℝ)-1) ∧ 4*(h:ℝ)-1 ≤ L ∧
       B+1/L ≤ 1/4 ∧ 4*h*(B+1/L) ≤ 1/2 := by
  have lp : 0<L := by linarith
  have ap : 0<A := by linarith
  let h := ⌊L/(16*A)⌋₊
  have hp : 0 < h := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hu : (h:ℝ)*(16*A) ≤ L :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hd : L < ((h:ℝ)+1)*(16*A) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have z : B+1/L ≤ (2*A)/L := by
    apply (add_le_add_left cap (1/L)).trans
    rw [← add_div]; gcongr; linarith
  refine ⟨h,hp,?_,?_,z.trans ?_,(mul_le_mul_of_nonneg_left z (by positivity)).trans ?_⟩
  · nlinarith
  · nlinarith
  · rw [div_le_iff₀ lp]; linarith
  rw [← mul_div_assoc,div_le_iff₀ lp]; linarith

theorem lemma18 (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) :
    ∃ (h : ℕ) (T : ↥P → Finset (Tile V h)), 0<h ∧
      L ≤ 32*A*(4*(h:ℝ)-1) ∧ 4*(h:ℝ)-1 ≤ L ∧
      (∀ j : ↥P, Records G U j.val.1 j.val.2 (dist G w j.val) (1/L) (T j)) ∧
      W P U w ≤ 8*ρ*A*Fintype.card (Σ j, ↥(T j)) := by
  have lp : 0<L := by linarith
  obtain ⟨h,hp,x,z,s,l⟩ := quarters_scale ha hl cap
  obtain ⟨T,g,p⟩ := lemma27 v hb (by positivity : 0<1/L) s l hp m stay hr
  refine ⟨h,T,hp,x,z,g,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0<1/L)
  apply p.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤8))
      (Nat.cast_nonneg _)) hr)
  exact le_of_eq (by ring)
end Directed.Source
