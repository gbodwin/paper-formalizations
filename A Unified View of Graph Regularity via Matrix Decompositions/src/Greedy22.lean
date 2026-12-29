import Dual22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {U V : Type} [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ} {n : ℕ}

theorem triangular (w : Fin n → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ 2^n + ∑ j ∈ univ.filter (i < ·), w j) :
    ∀ i, w i ≤ 4^n := by
  have claim (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, i < j → j ∈ s) :
      (∑ i ∈ s, w i) + 2^n ≤ (2:ℝ)^s.card * 2^n := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with h|h
      · simp [h]
      let i := s.min' h
      have hi : i ∈ s := min'_mem _ _
      have he : s.erase i = univ.filter (i < ·) := by
        ext j
        simp only [mem_erase,mem_filter,mem_univ,true_and]
        exact ⟨fun hh => lt_of_le_of_ne (min'_le _ _ hh.2) (Ne.symm hh.1),
          fun hh => ⟨hh.ne',hs i hi j hh⟩⟩
      have hh := ih (s.erase i) (erase_ssubset hi) (by
        rw [he]
        simp only [mem_filter,mem_univ,true_and]
        exact fun _ h1 _ h2 => h1.trans h2)
      have ht := hw i
      rw [← he] at ht
      have hc : s.card = (s.erase i).card+1 := (card_erase_add_one hi).symm
      rw [hc,pow_succ,← add_sum_erase _ _ hi]
      linarith
  intro i
  have h := claim univ (fun _ _ _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fin,← mul_pow] at h
  norm_num at h
  have hi := single_le_sum (f := w) (fun j _ => hn j) (mem_univ i)
  linarith [show 0 ≤ (2:ℝ)^n by positivity]

def residual (u : U → ℝ) (v : V → ℝ) (X Y : U × V → ℝ) (p : U × V) :=
  u p.1 * v p.2 * (X p-Y p)

def Prefix (u : U → ℝ) (v : V → ℝ) (X : U × V → ℝ) (A : Fin n → Box U V) :=
  ∀ i, ∃ (c : Fin n → ℝ) (z : ℝ), 0 < z ∧
    let F := residual u v X (fun p => ∑ j ∈ univ.filter (· < i),
      if (A j).hit p then c j else 0)
    Test u v F z ∧ |read F (A i).hit| = z*√(area u v (A i).hit) ∧
    0 < area u v (A i).hit ∧ ∀ j < i, read F (A j).hit = 0

theorem coeff (hu : Prob u) (hv : Prob v)
    {X : U × V → ℝ} (A : Fin n → Box U V) (hp : Prefix u v X A)
    (he : energy u v (value A) ≤ 1) :
    ∀ i, |(A i).c| * √(area u v (A i).hit) ≤ 4^n := by
  let w := fun i => |(A i).c| * √(area u v (A i).hit)
  apply triangular w (fun _ => by unfold w; positivity)
  intro i
  obtain ⟨c,z,hz,ht,hi,_,orth⟩ := hp i
  let F := residual u v X (fun p => ∑ j ∈ univ.filter (· < i),
    if (A j).hit p then c j else 0)
  let g := fun j => (A j).c * read F (A j).hit
  let s := univ.filter (i < ·)
  have eq : eval F (value A) = g i + ∑ j ∈ s, g j := by
    rw [expand]
    have ha : ∑ j, g j = ∑ j ∈ insert i s, g j := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      have hji : j < i := by simp [s] at hj; omega
      unfold g
      exact mul_eq_zero_of_right _ (orth j hji)
    rw [sum_insert (show i ∉ s by simp [s])] at ha
    exact ha
  have hi' : |g i| = w i*z := by
    unfold g w
    rw [abs_mul,show |read F (A i).hit| = _ from hi]
    ring
  have hs : |∑ j ∈ s, g j| ≤ (∑ j ∈ s, w j)*z := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    unfold g w
    rw [abs_mul,mul_assoc,mul_comm (√_)]
    exact mul_le_mul_of_nonneg_left (ht (A j).row (A j).col) (abs_nonneg _)
  have hd := dual hu hv hz (F := F) ht A he
  rw [Fintype.card_fin] at hd
  have hd' := abs_sub (eval F (value A)) (∑ j ∈ s, g j)
  rw [eq,add_sub_cancel_right,hi',← eq] at hd'
  apply le_of_mul_le_mul_right _ hz
  rw [add_mul]
  exact hd'.trans (add_le_add hd hs)

theorem greedy (hu : Prob u) (hv : Prob v) (hp : ∀ y, 0 < v y)
    {r : ℕ} (hr : 0 < r) {X : U × V → ℝ} (A : Fin n → Box U V)
    (hn : n ≤ r) (hs : Prefix u v X A) (hd : depthTwo A)
    (he : energy u v (value A) ≤ 1) (J : ℕ) (hj : 7*(r:ℝ)+2 ≤ (4/3:ℝ)^J) :
    Bound u v (value A) (3*r+66*r*(J+1)) :=
  short_tail hu hv hp hr A (by simpa using hn) hd he
    (fun i => (coeff hu hv A hs he i).trans (pow_le_pow_right₀ (by norm_num) hn)) J hj
end Wrap
