import FixedStretch.Thresholds
namespace FixedStretch.Transfer
open Finset Grouping SimpleGraph
attribute [local instance] Classical.propDecidable

theorem tariff : Tariff factor := by
  obtain ⟨H,hH⟩ := eventually_band
  refine ⟨H,?_⟩
  intro h hh
  obtain ⟨hpos,hband⟩ := hH h hh
  obtain ⟨N,hN⟩ := eventually_size h hpos
  refine ⟨N,?_⟩
  intro X _ _ hn P u h₀ hm hu
  let n := Fintype.card X
  obtain ⟨hn',hs,hsmall⟩ := hN n hn
  obtain ⟨hp,hbig,hwidth,hw⟩ := hband u h₀
  have hcard : P.card ≤ n^2 := by simpa [Point,n,sq] using card_le_univ P
  obtain ⟨hT,hm',hl⟩ := scale_ok n u P.card hn' hp hm hcard
  let r := u^12
  let c := coeff (h^4)
  let B := level n c r
  have hL : u^11 ≤ P.card := (Nat.pow_le_pow_right hp (by decide : 11 ≤ 12)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hm')
  have main := packed P (h^4) r B (u^11) (factor*h) (u^20) (width n^2)
    (by unfold r;positivity) (Nat.le_add_right _ _) (by positivity)
    hL hwidth hm' (Nat.le_mul_of_pos_right _ hpos) hn' (upper_level n c u P.card hn' hp hs hm hcard) hl hT
  by_cases hx : h^4 < u^5
  · exact main (Or.inl (tall h u hbig hx))
  have hj : u ≤ h := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    ((le_of_not_gt hx).trans (Nat.pow_le_pow_right hpos (by decide)))
  obtain ⟨hprice,hg,d,J,hd,hp',hJ,hk⟩ := hsmall u hp hj
  by_cases ht : PatchIn P (u^20) (width n^2)
  · have ht' : 0 < width n := Nat.succ_pos _
    exact pay_patch P h u (width n^2) hp (by positivity) ht
      (patch_price h n u _ hp hw (le_of_not_gt hx) hprice)
  exact main (Or.inr ⟨ht,hg,d,J,hd,(Nat.mul_le_mul_right _ hu).trans hp',hJ,hk⟩)

theorem unweighted_oracle :
    ∃ K H : ℕ, ∀ h ≥ H, ∃ N : ℕ, ∃ bits : ℕ → ℕ,
      Fits .edge 3 (h^4) bits ∧ ∀ n ≥ N, (bits n)^2 ≤ K*h^2*n^3 :=
  ⟨4*(multiplier factor)^2,total_rate factor tariff⟩

theorem localBounds : LocalBounds := by
  intro C _
  obtain ⟨H,hH⟩ := tariff
  let z := C*(4*(multiplier factor)^2)
  let h := H+z+1
  have hh : H ≤ h ∧ z < h ∧ 0 < h := by unfold h;omega
  obtain ⟨N,hN⟩ := hH h hh.1
  refine ⟨h^4,Nat.pow_pos hh.2.2,N+1,bill factor h,?_,?_⟩
  · intro n hn
    have hn' : 0 < n := by omega
    have hx := Nat.pow_le_pow_left (bill_bound factor h n (n^2)) 2
    rw [mul_pow,mul_pow] at hx
    have hp := hh.2.2
    calc
      _ ≤ C*((multiplier factor)^2*h^2*(4*n^3)) :=
        Nat.mul_le_mul_left _ (hx.trans (Nat.mul_le_mul_left _ (grid_size hn').2))
      _ = z*(h^2*n^3) := by unfold z; ring
      _ < h^2*(h^2*n^3) := Nat.mul_lt_mul_of_pos_right
        (hh.2.1.trans_le (Nat.le_self_pow (by decide) _)) (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hn'))
      _ = h^4*n^3 := by ring
  intro V _ _ hn
  exact billing factor h hh.2.2 (hN V (by omega))

theorem not_uniform : ¬ Uniform := reduction localBounds
end FixedStretch.Transfer
