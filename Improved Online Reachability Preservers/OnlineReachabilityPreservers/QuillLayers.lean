import OnlineReachabilityPreservers.QuillMiss

/-! A decreasing sequence of sets with a strict majority of successful colorings. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
noncomputable def keep (rows : Family n p) (k q : ℕ) (S : Finset (Point n p)) :=
  S.filter fun e => Fintype.card (Palette n p q) < 2*(wins rows k q S e).card

theorem step (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (sub : S ⊆ pieceIncidences rows univ) (q : ℕ) [NeZero q] :
    S.card ≤ (keep rows k q S).card + 8*q*B := by
  classical
  let A := keep rows k q S
  let N := Fintype.card (Palette n p q)
  have pos : 0 < N := Fintype.card_pos
  have low (e) (m : e ∈ S \ A) : N ≤ 2*((wins rows k q S e)ᶜ).card := by
    have off := (mem_sdiff.mp m).2
    have mem := (mem_sdiff.mp m).1
    have h : ¬ N < 2*(wins rows k q S e).card :=
      fun lt => off (mem_filter.mpr ⟨mem,lt⟩)
    have eq : ((wins rows k q S e)ᶜ).card + (wins rows k q S e).card = N :=
      card_compl_add_card _
    omega
  have small : (S \ A).card ≤ 8*q*B := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _e ∈ S \ A, N := by simp
      _ ≤ ∑ e ∈ S \ A, 2*((wins rows k q S e)ᶜ).card := sum_le_sum low
      _ ≤ ∑ e ∈ S, 2*((wins rows k q S e)ᶜ).card := sum_le_sum_of_subset sdiff_subset
      _ ≤ 2*(N*(4*q*B)) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_failure ss full sub q)
      _ = _ := by ring
  have eq := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
  change S.card ≤ A.card + _
  omega

noncomputable def level (rows : Family n p) (k q : ℕ) : ℕ → Finset (Point n p)
  | 0 => pieceIncidences rows univ
  | j+1 => keep rows k q (level rows k q j)

theorem prior (rows : Family n p) (k q j : ℕ) :
    level rows k q (j+1) ⊆ level rows k q j := by
  rw [level]; exact filter_subset _ _

theorem within (rows : Family n p) (k q j : ℕ) :
    level rows k q j ⊆ pieceIncidences rows univ := by
  induction j with
  | zero => rw [level]
  | succ j ih => exact (prior ..).trans ih

theorem account (ss : ∀ i, (rows i).Nodup) (full : FullMaximum n p k B)
    (q j : ℕ) [NeZero q] :
    mass rows ≤ (level rows k q j).card + j*(8*q)*B := by
  induction j with
  | zero => simp [level,pieceIncidences_card ss,mass]
  | succ j ih =>
    have h := step ss full (within rows k q j) q
    rw [level,Nat.succ_mul,add_mul]
    omega

end OnlineReachabilityPreservers.Comparison.Quill
