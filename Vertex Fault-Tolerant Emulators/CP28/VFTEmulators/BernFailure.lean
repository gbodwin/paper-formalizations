import VFTEmulators.BernEstimate
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

theorem counterexample (r : ℕ) (hr : 16 ≤ r) :
    let t := 2^r
    let s₀ := family t
    let n := vertices t
    let p := rate n s₀.d
    let q := prob (coins (Pt s₀)) p (test s₀)
    Fintype.card (Pt s₀) = n ∧ s₀.f = t^3 ∧ s₀.f^2 < n ∧ s₀.d^3 = s₀.f*n ∧
    (∀ i j, s(i,j) ∈ graph s₀ → i ≠ j) ∧ Legal (graph s₀) s₀.d kept ∧
    (∀ i, (nbr (graph s₀) (core i)).card = s₀.d+1) ∧
    (faults s₀).card = s₀.f ∧ (∀ i, core i ∉ faults s₀) ∧
    Adj (graph s₀) (core false) (core true) ∧
    0 ≤ p ∧ p ≤ 1/4 ∧ prob (coins (Pt s₀)) p (fun _ => True) = 1 ∧
    q ≤ 432*(r:ℝ)/t ∧ q ≤ 1/4 ∧ 3/4 ≤ claim n s₀.f ∧ q < claim n s₀.f ∧
    (∃ N : Pt s₀ → Finset (Pt s₀), Legal (graph s₀) s₀.d N ∧
      ∀ A, success (graph s₀) N (faults s₀) (core false) (core true) A) := by
  let t := 2^r
  have ht : 2 ≤ t := by have := expRatio hr;unfold t;omega
  have hd := enough ht
  let s₀ := family t
  let p := rate (vertices t) s₀.d
  have hp : 0 ≤ p := validRate t
  have a1 : ((t:ℝ)+1)^2*p ≤ 432*r/(t:ℝ) := estimate (by omega) (logBound (by omega : 1 ≤ r))
  have m : 432*(r:ℝ)/t ≤ 1/4 := small hr
  have b : p ≤ 1/4 :=
    (le_mul_of_one_le_left hp (by nlinarith [Nat.cast_nonneg (α:=ℝ) t] :
      (1:ℝ) ≤ ((t:ℝ)+1)^2)).trans (a1.trans m)
  have e := (low (s:=s₀) hp (by linarith)).trans a1
  have threshold := largeClaim ht
  exact ⟨fits ht,rfl,strict t,cube t,simple,legal hd,denseCore,sizeF _,live _,adjacent _,
    hp,b,total ..,e,e.trans m,threshold,lt_of_le_of_lt (e.trans m)
      (lt_of_lt_of_le (by norm_num) threshold),alternative hd⟩

theorem arbitrarilySmall (M : ℕ) :
    ∃ r : ℕ, 16 ≤ r ∧ M ≤ r ∧
      (M:ℝ)*prob (coins (Pt (family (2^r))))
        (rate (vertices (2^r)) (family (2^r)).d) (test (family (2^r))) ≤ 1 := by
  let r := 16+432*M
  have hr : 16 ≤ r := by unfold r;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := counterexample r hr
  refine ⟨r,hr,by unfold r;omega,(mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg M)).trans ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_one (by positivity)).mpr
  have le : M*(432*r) ≤ 2^r := by
    apply le_trans _ (Overflow.square (by omega))
    have b : 432*M ≤ r := by unfold r;omega
    nlinarith only [Nat.mul_le_mul_right r b]
  exact_mod_cast le

end
end VFTEmulators.Bern
