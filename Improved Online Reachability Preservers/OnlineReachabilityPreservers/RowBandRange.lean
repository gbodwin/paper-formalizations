import OnlineReachabilityPreservers.RowBandExceptions
import OnlineReachabilityPreservers.InteriorHalf
import OnlineReachabilityPreservers.CascadeLattice

/-! The lattice and the fourth-power estimate remove the two tails. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k b r C D : ℕ} {rows : Family n p}

theorem Flat.weaken (h : Flat n p k M C) (le : C ≤ D) : Flat n p k M D := by
  obtain ⟨v,hv,q,hq,a,pq,pa,low,clean⟩ := h
  exact ⟨v,hv,q,hq,a,pq,pa,low.trans (Nat.mul_le_mul_right _ le),clean⟩

theorem of_full (h : Cascade.Output n p k M C) (pos : 0 < M) : Flat n p k M (4*C) := by
  obtain ⟨v,hv,q,hq,out,nd,ok,low,high,caps⟩ := h
  have clean : Clean n p k M C := ⟨v,hv,q,hq,out,nd,ok.halfFree,low,high,caps⟩
  exact clean.flat pos

theorem of_dense (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8)
    (large : 576 * max n p < mass rows)
    (high : 160000 * (k-5) * n^3 * p^2 ≤ (mass rows)^4) :
    Flat n p k (mass rows) (16*294) := by
  let h := k-4
  have eq : h+4 = k := by unfold h; omega
  have hlow : 2 ≤ h := by omega
  have hhigh : h+6 ≤ 10 := by omega
  have dense : 11*n*(h+6) ≤ mass rows := (Nat.mul_le_mul_left _ hhigh).trans (by omega)
  have valid : HalfBridgeFree (Before rows) (h+4) := by rwa [eq]
  rw [show k-5 = h-1 by omega] at high
  obtain ⟨v,hv,q,hq,out,nd,free,low,_,caps⟩ :=
    Detour.Interior.regularization_list_frozen_half_interior rows ss hlow valid hn hp dense
      (by change p ≤ mass rows; omega) high
  rw [eq] at free
  let S := ∑ i, (out i).length
  change mass rows ≤ 294 * S at low
  have pq : 0 < q := by
    by_contra! zero
    have : S = 0 := by simp [S,show q = 0 by omega]
    omega
  have ne : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,pq⟩,mem_univ _⟩
  obtain ⟨i,_,least⟩ := exists_min_image univ (fun i => (out i).length) ne
  let a := (out i).length
  have sm (j) : (out j).length ≤ 16*a := by
    have lower : (mass rows : ℝ) ≤ a * (4*(p : ℝ)) :=
      (div_le_iff₀ (by positivity : 0 < 4*(p:ℝ))).mp (caps.2 i).1
    have upper : ((out j).length:ℝ)*p ≤ 4*(mass rows : ℝ) :=
      (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mp (caps.2 j).2
    have le : ((out j).length:ℝ) ≤ 16*a := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (p:ℝ))
      linarith
    exact_mod_cast le
  have bound : S ≤ 16*(q*a) := calc
    _ ≤ ∑ _ : Fin q, 16*a := sum_le_sum fun j _ => sm j
    _ = _ := by simp [mul_left_comm]
  have pa : 0 < a := by
    by_contra! zero
    rw [show a = 0 by omega,mul_zero,mul_zero] at bound
    omega
  refine ⟨v,hv,q,hq,a,pq,pa,?_,shorten nd free (fun j => least j (mem_univ _))⟩
  exact low.trans ((Nat.mul_le_mul_left 294 bound).trans_eq (by ring))

def Middle (n p k M : ℕ) : Prop :=
  576*max n p < M ∧ 72^6*(n^4*p^3) < M^6 ∧ M^4 < 160000*(k-5)*n^3*p^2

theorem tails (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (hn : 0 < n) (hp : 0 < p) (lo : 6 ≤ k) (hi : k ≤ 8) (pos : 0 < mass rows)
    (outside : ¬ Middle n p k (mass rows)) : Flat n p k (mass rows) (4*(1152*523)) := by
  by_cases small : mass rows ≤ 576*max n p
  · exact of_full (Cascade.linear hn hp pos (by decide)
      (small.trans (Nat.mul_le_mul_right _ (by decide)))) pos
  by_cases low : mass rows ^ 6 ≤ 72^6*(n^4*p^3)
  · exact of_full (Cascade.lattice hn hp pos (fun _ => low)) pos
  have high := le_of_not_gt fun lt => outside ⟨lt_of_not_ge small,lt_of_not_ge low,lt⟩
  exact (of_dense ss ok hn hp lo hi (lt_of_not_ge small) high).weaken (by decide)

end OnlineReachabilityPreservers.RowBand
