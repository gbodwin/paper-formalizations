import Directed.HeightProject
namespace Directed.Height
open Finset
open scoped Classical

def allowance : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b =>
    let t := allowance n (4*b+1)
    max t (b+n*(b+t+1)+1+b)

variable {J : Type} {T : Finset (Row J)} {S : Finset J} {j : J}
    {x : J → ℚ} {b n : ℕ}

theorem extend (hj : j ∉ S) (hs : S.card ≤ n) (h : Bounded T b)
    (f : Fits S (project j T) x) (hx : ∀ k, Small (allowance n (4*b+1)) (x k)) :
    ∃ y, Fits (insert j S) T y ∧ ∀ k, Small (allowance (n+1) b) (y k) := by
  let t := allowance n (4*b+1)
  let d (p : Row J) := p.2 - ∑ k ∈ S, p.1 k * x k
  have hu : ∀ p ∈ T, 0 ≤ p.1 j → 0 ≤ d p := fun p hp he =>
    sub_nonneg.mpr (f.2 p (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)))
  have hm : ∀ p ∈ T, ∀ q ∈ T, 0 < p.1 j → q.1 j < 0 →
      0 ≤ -q.1 j * d p + p.1 j * d q := by
    intro p hp q hq hpos hneg
    have he : (p,q) ∈ pairs j T :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hpos,hneg⟩
    have u := f.2 _ (mem_union_right _ (mem_image_of_mem (cancel j) he))
    simp only [cancel,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at u
    unfold d
    linarith only [u]
  have hd : ∀ p ∈ T, Small (b+n*(b+t+1)+1) (d p) := by
    intro p hp
    have a := small_sum (b:=b+t) S (fun k => p.1 k*x k)
      (fun k _ => ((h p hp).1 k).mul (hx k))
    rw [show d p = p.2 + -(∑ k ∈ S, p.1 k * x k) from sub_eq_add_neg ..]
    exact (h p hp).2.add (a.neg.mono (Nat.mul_le_mul_right _ hs))
  obtain ⟨z,hz,hn,hbound⟩ := interval T (fun p => p.1 j) d hu hm
    (fun p hp => (h p hp).1 j) hd
  refine ⟨Function.update x j z,⟨?_,?_⟩,?_⟩
  · intro k
    by_cases e : k = j
    · subst k; rw [Function.update_self]; exact hn
    rw [Function.update_of_ne e]; exact f.1 k
  · intro p hp
    rw [sum_insert hj,Function.update_self]
    have eq : ∑ k ∈ S, p.1 k * Function.update x j z k = ∑ k ∈ S, p.1 k * x k := by
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)]
    rw [eq]
    exact le_sub_iff_add_le.mp (hbound p hp)
  intro k
  rw [allowance]
  by_cases e : k = j
  · subst k; rw [Function.update_self]; exact hz.mono (le_max_right ..)
  rw [Function.update_of_ne e]
  exact (hx k).mono (le_max_left ..)

theorem bounded_feasible (hs : S.card ≤ n) (h : Bounded T b) (f : Fits S T x) :
    ∃ y, Fits S T y ∧ ∀ k, Small (allowance n b) (y k) := by
  induction n generalizing S T b with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    exact ⟨fun _ => 0,⟨fun _ => le_rfl,fun p hp => by simpa using f.2 p hp⟩,fun _ => zero _⟩
  | succ n ih =>
    rcases eq_empty_or_nonempty S with e | he
    · subst S
      exact ⟨fun _ => 0,⟨fun _ => le_rfl,fun p hp => by simpa using f.2 p hp⟩,fun _ => zero _⟩
    obtain ⟨j,hj⟩ := he
    have a := notMem_erase j S
    have c : (S.erase j).card ≤ n := by rw [card_erase_of_mem hj]; omega
    have u : Fits (insert j (S.erase j)) T x := by rw [insert_erase hj]; exact f
    obtain ⟨y,g,k⟩ := ih c (shrink h j) (restrict a u)
    rw [← insert_erase hj]
    exact extend a c h g k
end Directed.Height
