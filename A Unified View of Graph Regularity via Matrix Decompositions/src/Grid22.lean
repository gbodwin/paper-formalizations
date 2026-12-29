import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I : Type} [Fintype I] {q : ℕ} {t : ℝ}

def tag (t : ℝ) (hq : 0 < q) (a : ℝ) : Fin q :=
  ⟨⌊(|a|+t)/(2*t)⌋₊ % q,Nat.mod_lt _ hq⟩

def marks (t : ℝ) (j : Fin q) (a : ℝ) :=
  insert 0 ((range (⌊a/(2*t)⌋₊+1)).filter fun n => n%q = j.val)

theorem nz (t : ℝ) (j : Fin q) (a : ℝ) : (marks t j a).Nonempty :=
  ⟨0, by simp [marks]⟩

def last (t : ℝ) (j : Fin q) (a : ℝ) := (marks t j a).max' (nz t j a)
def cut (t : ℝ) (j : Fin q) (a : ℝ) : ℝ := last t j a * (2*t)
def remv (t : ℝ) (j : Fin q) (a : ℝ) : ℝ :=
  if 0 ≤ a then cut t j |a| else -(cut t j |a|)

theorem spec (ht : 0 < t) (j : Fin q) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    n ∈ marks t j a ↔ n = 0 ∨ ((n:ℝ)*(2*t) ≤ a ∧ n%q = j.val) := by
  simp only [marks,mem_insert,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (div_nonneg ha (by positivity : 0 ≤ 2*t)), le_div_iff₀ (by positivity : 0 < 2*t)]

theorem last_le (ht : 0 < t) (j : Fin q) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ cut t j a ∧ cut t j a ≤ a := by
  have e := (spec ht j ha _).mp (max'_mem _ (nz t j a))
  unfold cut last
  refine ⟨by positivity,?_⟩
  rcases e with e|e
  · rw [e]; simpa using ha
  · exact e.1

theorem within (ht : 0 < t) (j : Fin q) {a : ℝ} (ha : 0 ≤ a) :
    a - cut t j a ≤ q*(2*t) := by
  let n := last t j a
  have hh : n = 0 ∨ ((n:ℝ)*(2*t) ≤ a ∧ n%q = j.val) :=
    (spec ht j ha _).mp (max'_mem _ (nz t j a))
  have hq : 0 < q := Nat.zero_lt_of_lt j.isLt
  obtain ⟨k,hk,hk',hk''⟩ : ∃ k : ℕ, n < k ∧ k ≤ n+q ∧ k%q = j.val := by
    rcases hh with h|h
    · by_cases hj : j.val = 0
      · exact ⟨q,by omega,by omega,by simp [hj]⟩
      · exact ⟨j.val,by omega,by omega,Nat.mod_eq_of_lt j.isLt⟩
    · exact ⟨n+q,by omega,le_rfl,(Nat.add_mod_right _ _).trans h.2⟩
  have hb : a < (k:ℝ)*(2*t) := by
    by_contra! he
    exact hk.not_ge (le_max' _ _ ((spec ht j ha _).mpr (.inr ⟨he,hk''⟩)))
  have hle : (k:ℝ) ≤ n+ (q:ℝ) := by exact_mod_cast hk'
  change a - (n:ℝ)*(2*t) ≤ _
  linarith [mul_le_mul_of_nonneg_right hle ht.le]

theorem small (ht : 0 < t) (j : Fin q) {a : ℝ} (ha : |a| < t) :
    remv t j a = 0 := by
  have h : last t j |a| = 0 := by
    by_contra h
    have hh : (1:ℝ) ≤ last t j |a| := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hx := (last_le ht j (abs_nonneg a)).2
    unfold cut at hx
    linarith [mul_le_mul_of_nonneg_right hh ht.le]
  simp [remv,cut,h]

theorem tagged (ht : 0 < t) (hq : 0 < q) (j : Fin q) {a b : ℝ}
    (h : cut t j |a| < cut t j |b|) (h2 : |b|-|a| < t) :
    tag t hq a = j ∧ tag t hq b = j := by
  let k := last t j |b|
  have hk : k ≠ 0 := by
    intro he
    have h0 : cut t j |b| = 0 := by unfold cut; rw [show last t j |b| = 0 from he]; simp
    linarith [(last_le ht j (abs_nonneg a)).1]
  have he : k = 0 ∨ ((k:ℝ)*(2*t) ≤ |b| ∧ k%q = j.val) :=
    (spec ht j (abs_nonneg b) _).mp (max'_mem _ (nz t j |b|))
  obtain ⟨he1,he2⟩ := he.resolve_left hk
  have ha : |a| < (k:ℝ)*(2*t) := by
    by_contra! hb
    have hle : k ≤ last t j |a| :=
      le_max' _ _ ((spec ht j (abs_nonneg a) _).mpr (.inr ⟨hb,he2⟩))
    exact h.not_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hle : (k:ℝ) ≤ last t j |a|) (by positivity))
  have one (x : ℝ) (hx : (k:ℝ)*(2*t)-t ≤ |x|) (hy : |x| < (k:ℝ)*(2*t)+t) :
      tag t hq x = j := by
    have hf : ⌊(|x|+t)/(2*t)⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by positivity : 0 < 2*t),
        div_lt_iff₀ (by positivity : 0 < 2*t)]
      constructor <;> linarith
    apply Fin.ext
    simp only [tag,hf,he2]
  exact ⟨one a (by linarith) (by linarith),one b (by linarith) (by linarith)⟩

theorem pair (ht : 0 < t) (hq : 0 < q) (j : Fin q) {a b : ℝ}
    (h : |a+b| < t) (hn : remv t j a + remv t j b ≠ 0) :
    tag t hq a = j ∧ tag t hq b = j ∧ |remv t j a + remv t j b| ≤ q*(2*t)+t := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hc : 0 ≤ a ∧ b < 0 ∨ a < 0 ∧ 0 ≤ b := by
    by_contra hx
    push Not at hx
    have h1 : |a| < t ∧ |b| < t := by
      rcases le_or_gt 0 a with ha|ha
      · have hb := hx.1 ha
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
        constructor <;> linarith
      · have hb := hx.2 ha
        rw [abs_of_neg ha, abs_of_neg hb]
        constructor <;> linarith
    exact hn (by rw [small ht j h1.1,small ht j h1.2,add_zero])
  have ha := within ht j (abs_nonneg a)
  have hb := within ht j (abs_nonneg b)
  have hc1 := (last_le ht j (abs_nonneg a)).2
  have hc2 := (last_le ht j (abs_nonneg b)).2
  have hd : |a| - |b| < t ∧ |b| - |a| < t ∧
      |remv t j a + remv t j b| ≤ q*(2*t)+t ∧ cut t j |a| ≠ cut t j |b| := by
    unfold remv at *
    rw [abs_le]
    rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [ite_eq_left h1,ite_eq_right h2.not_ge] at hn ⊢
      have he : |a| = a := abs_of_nonneg h1
      have hf : |b| = -b := abs_of_neg h2
      refine ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,fun e => hn (by linarith)⟩
    · rw [ite_eq_right h1.not_ge,ite_eq_left h2] at hn ⊢
      have he : |a| = -a := abs_of_neg h1
      have hf : |b| = b := abs_of_nonneg h2
      refine ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,fun e => hn (by linarith)⟩
  rcases lt_or_gt_of_ne hd.2.2.2 with hlt|hgt
  · obtain ⟨he,hf⟩ := tagged ht hq j hlt hd.2.1
    exact ⟨he,hf,hd.2.2.1⟩
  · obtain ⟨he,hf⟩ := tagged ht hq j hgt hd.1
    exact ⟨hf,he,hd.2.2.1⟩

theorem grid {r : ℕ} (hr : 0 < r) (hi : Fintype.card I ≤ r)
    (a : I → ℝ) (ht : 0 < t) :
    ∃ (d : I → ℝ) (s : Finset I), s.card*s.card ≤ r ∧
      (∀ i, |a i-d i| ≤ 6*√r*t) ∧
      (∀ i, |a i| < t → d i = 0) ∧
      (∀ i k, |a i+a k| < t → d i+d k ≠ 0 →
        i ∈ s ∧ k ∈ s ∧ |d i+d k| ≤ 6*√r*t) := by
  let m := √(r:ℝ)
  have hm : m^2 = r := Real.sq_sqrt (by positivity)
  have hm1 : 1 ≤ m := by
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [show 0 ≤ m from Real.sqrt_nonneg _]
  let n := ⌈m⌉₊
  have hlo : m ≤ (n:ℝ) := Nat.le_ceil _
  have hhi : (n:ℝ) < m+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ m)
  have hn : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  let f := fun i => tag t hn (a i)
  let S := fun j => univ.filter fun i => f i = j
  have sumc : ∑ j, (S j).card = Fintype.card I := by
    unfold S
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  obtain ⟨j,hj⟩ : ∃ j, ((S j).card:ℝ) ≤ m := by
    by_contra! h
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have he : ∑ _ : Fin n, m < ∑ j, ((S j).card:ℝ) :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
    rw [← Nat.cast_sum,sumc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    nlinarith [show (Fintype.card I:ℝ) ≤ r by exact_mod_cast hi]
  have hu : (n:ℝ)*(2*t)+t ≤ 6*m*t := by
    nlinarith [mul_le_mul_of_nonneg_right (show 2*(n:ℝ)+1 ≤ 6*m by linarith) ht.le]
  refine ⟨fun i => remv t j (a i),S j,?_,?_,fun _ h => small ht j h,?_⟩
  · exact_mod_cast (show ((S j).card:ℝ)*(S j).card ≤ r by
      nlinarith [Nat.cast_nonneg (α := ℝ) (S j).card])
  · intro i
    have he := within ht j (abs_nonneg (a i))
    have hf := (last_le ht j (abs_nonneg (a i))).2
    change _ ≤ 6*m*t
    rw [abs_le]
    simp only [remv]
    split
    next h => rw [abs_of_nonneg h] at he hf ⊢; constructor <;> linarith
    next h => rw [abs_of_neg (lt_of_not_ge h)] at he hf ⊢; constructor <;> linarith
  · intro i k h h'
    obtain ⟨hi',hk,hb⟩ := pair ht hn j h h'
    exact ⟨mem_filter.mpr ⟨mem_univ _,hi'⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,hb.trans hu⟩

end Wrap
