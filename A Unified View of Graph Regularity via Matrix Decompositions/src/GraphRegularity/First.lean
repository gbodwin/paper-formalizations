import GraphRegularity.Clique
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace GraphRegularity.Clique
variable {V : Type} [Fintype V]
def ones (V : Type) : V → ℝ := fun _ => 1
def whole (V : Type) : Cut V := (fun _ => true,fun _ => true)

def side (a : V → Bool) := univ.filter (fun i => a i)

theorem rect_eq_sub (A : Mat V) (C : Cut V) :
    rect A C = sub A (side C.1) (side C.2) := by
  rw [rect,← sum_filter,sub]
  congr 1
  ext p
  simp [inside,side]

theorem norm_atom (C : Cut V) :
    ‖atom (ones V) C‖ = Real.sqrt (((side C.1).card:ℝ) * (side C.2).card) := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  have hh : (univ.filter fun p => inside C p) = side C.1 ×ˢ side C.2 := by
    ext p
    simp [inside,side]
  simp only [atom,ones,root,one_mul,Real.sqrt_one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_one]

theorem inner_atom (A : Mat V) (C : Cut V) :
    ⟪input A (ones V),atom (ones V) C⟫ = rect A C := by
  simp [PiLp.inner_apply,input,atom,ones,root,rect]

theorem score_eq (A : Mat V) (C : Cut V) :
    score (input A (ones V)) (atom (ones V) C) = val A (side C.1) (side C.2) := by
  rw [score,inner_atom,norm_atom,rect_eq_sub,val]

theorem chosen_max (A : Mat V) (i : ℕ) (C : Cut V) :
    let X := input A (ones V)
    let a := atom (ones V)
    score (X - approx X a i) (a C) ≤ score (X - approx X a i) (a (pick X a i)) := by
  intro X a
  exact (univ.exists_max_image (fun D => score (X - approx X a i) (a D)) univ_nonempty).choose_spec.2 C (mem_univ _)

theorem full_of_max (A : Mat V) {b : ℝ} (hb : 0 < b)
    (ha : ∀ p, 3*b ≤ A p ∧ A p ≤ 5*b)
    (hm : total A = 4*b*(Fintype.card V:ℝ)^2)
    (C : Cut V) (hc : score (input A (ones V)) (atom (ones V) (whole V)) ≤
      score (input A (ones V)) (atom (ones V) C)) :
    atom (ones V) C = atom (ones V) (whole V) := by
  let F := (univ : Finset (V × V)).filter fun p => inside C p
  let n : ℝ := Fintype.card V
  let r := ‖atom (ones V) C‖
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have he : r^2 = F.card := by
    unfold r
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [atom,ones,root,one_mul,Real.sqrt_one,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsize : ((univ : Finset (V × V)).card:ℝ) = n^2 := by simp [n,Fintype.card_prod,sq]
  have hu : r ≤ n := by
    apply le_of_sq_le_sq _ hn
    rw [he,← hsize]
    exact_mod_cast card_le_univ F
  have hf : F = univ := by
    suffices n ≤ r by
      apply eq_of_subset_of_card_le (subset_univ _)
      have : ((univ : Finset (V × V)).card:ℝ) ≤ F.card := by
        rw [hsize,← he]
        exact pow_le_pow_left₀ hn this 2
      exact_mod_cast this
    by_contra! hlt
    have hn' : 0 < n := hr.trans_lt hlt
    have hfull : rect A (whole V) = 4*b*n^2 := by simpa [total,rect,whole,inside,n] using hm
    have hw : ‖atom (ones V) (whole V)‖ = n := by
      rw [norm_atom]
      simp [side,whole,n]
    rw [score,score,inner_atom,inner_atom,hfull,hw,abs_of_pos (by positivity),
      show 4*b*n^2/n = 4*b*n by field_simp] at hc
    change _ ≤ |rect A C| / r at hc
    have hp : 0 < r := by
      rcases hr.eq_or_lt with h|h
      · rw [← h,div_zero] at hc
        exact (not_lt_of_ge hc (by positivity)).elim
      · exact h
    have hrect : rect A C = ∑ p ∈ F,A p := by rw [rect,← sum_filter]
    rw [hrect,abs_of_nonneg (sum_nonneg fun p _ => (show 0 ≤ 3*b by positivity).trans (ha p).1)] at hc
    have hlo := (le_div_iff₀ hp).mp hc
    have hhi := sum_le_sum (s := F) fun p _ => (ha p).2
    rw [sum_const,nsmul_eq_mul,← he] at hhi
    have hco := sum_le_sum (s := Fᶜ) fun p _ => (ha p).1
    rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ F),← he,
      ← card_univ,hsize] at hco
    have hsum : (∑ p ∈ F,A p) + ∑ p ∈ Fᶜ,A p = 4*b*n^2 :=
      (sum_add_sum_compl F A).trans hm
    have h1 : 4*n ≤ 5*r := by
      apply le_of_mul_le_mul_left _ (mul_pos hb hp)
      linarith only [hlo,hhi]
    have h2 := mul_pos (mul_pos hb (sub_pos.mpr hlt)) (show 0 < 3*r-n by linarith)
    linarith only [hlo,hco,hsum,h2]
  apply PiLp.ext
  intro p
  have hin : inside C p := (mem_filter.mp (show p ∈ F by simp [hf])).2
  have hw : inside (whole V) p := by simp [inside,whole]
  simp [atom,hin,hw]

def shifted (R : Mat V) (b : ℝ) : Mat V := fun p => 4*b + R p

theorem first_residual (R : Mat V) {b : ℝ} (hb : 0 < b)
    (ha : ∀ p, |R p| ≤ b) (hz : total R = 0) :
    let X := input (shifted R b) (ones V)
    let a := atom (ones V)
    X - approx X a 1 = input R (ones V) := by
  intro X a
  have hm : total (shifted R b) = 4*b*(Fintype.card V:ℝ)^2 := by
    unfold total shifted
    rw [sum_add_distrib,show (∑ p, R p) = 0 from hz,sum_const,card_univ,
      Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    ring
  have hmax := chosen_max (shifted R b) 0 (whole V)
  have ha0 : approx X a 0 = 0 := by simp [approx,stage]
  have hfull : a (pick X a 0) = a (whole V) := by
    apply full_of_max _ hb _ hm
    · change score (X-approx X a 0) _ ≤ score (X-approx X a 0) _ at hmax
      rwa [ha0,sub_zero] at hmax
    · intro p
      have hh := abs_le.mp (ha p)
      unfold shifted
      constructor <;> linarith
  have hs : stage X a 1 = Submodule.span ℝ {a (whole V)} := by
    rw [grow,hfull,stage,bot_sup_eq]
  have he : X - (4*b) • a (whole V) = input R (ones V) := by
    apply PiLp.ext
    intro p
    simp [X,input,shifted,a,atom,ones,whole,inside,root]
  have hv : (4*b) • a (whole V) ∈ stage X a 1 := by
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [approx,Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv]
  · exact he
  · intro w hw
    rw [hs] at hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [he,inner_smul_right,show a = atom (ones V) from rfl,inner_atom]
    simpa [rect,inside,whole,total] using congrArg (fun v => c*v) hz

end GraphRegularity.Clique
