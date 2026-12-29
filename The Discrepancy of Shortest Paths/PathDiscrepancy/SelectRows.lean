import PathDiscrepancy.ExactRows
import PathDiscrepancy.PathCounts

/-! Select exactly n·b distinct paths without changing the vertex set
or introducing a discrepancy hypothesis. The peak constant below covers
the fraction of available rows retained by this selection. -/
namespace PathDiscrepancy.Grid.Dyadic
open Ordered Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {k : ℕ}

def selected (h : Input R 1048576 2 (total k)) (P : Finset ℕ) (b : ℕ) :=
  h.L*h.m = total k ∧ h.D ≤ 1048576*b^2 ∧ 2 < h.L ∧
  P ⊆ h.P ∧ P.card = total k*b ∧
  LayeredInput P (nodes h.L h.m) (rows h.L h.j h.f) Prod.fst h.L h.M ∧
  h.L ≤ 2^k ∧ total k*(k+1) ≤ P.card ∧
  total k*h.M ≤ 65*(P.card*h.L) ∧ total k ≤ (1024*b*h.L)^2

theorem select_rows (hk : 32 ≤ k) (s : Sample R k) {b : ℕ}
    (low : 2^b ≤ total k) (high : total k < 2^(b+1)) :
    ∃ (h : Input R 1048576 2 (total k)) (P : Finset ℕ), selected h P b := by
  obtain ⟨h,l,m,_,peak,p,exp,scale,g⟩ := sample_data hk s (le_refl (total k))
  obtain ⟨kb,bk⟩ := log_range hk low high
  have plenty : total k*b ≤ h.P.card := by
    rw [p,card_range]
    exact (Nat.mul_le_mul_left _ bk).trans (enough_rows hk)
  obtain ⟨P,sub,card⟩ := exists_subset_card_eq plenty
  have n : h.L*h.m = total k := by rw [l,m]; rfl
  have gb : h.g ≤ b := by omega
  refine ⟨h,P,n,h.rise.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gb 2)),?_,
    sub,card,h.layered.subrows sub,h.size.trans_eq (congrArg (fun x : ℕ => 2^x) exp),?_,?_,?_⟩
  · have := (large hk).1
    omega
  · rw [card]
    exact Nat.mul_le_mul_left _ kb
  · rw [card,l,peak]
    exact peak_scale hk (by omega)
  apply (n.ge.trans h.scale).trans
  apply Nat.pow_le_pow_left
  rw [scale]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end PathDiscrepancy.Grid.Dyadic
