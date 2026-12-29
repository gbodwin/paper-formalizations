import SmallGrid
import SmallChord
import Marginal
namespace BH.Source

noncomputable def ticks (n : ℕ) := ⌊Real.log n⌋₊ + 1

theorem ticks_spec (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ ticks n ∧ Real.log n ≤ ticks n ∧ (ticks n : ℝ) ≤ Real.log n + 1 := by
  unfold ticks
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.succ_pos _,(Nat.lt_floor_add_one _).le,
    add_le_add_left (Nat.floor_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))) _⟩

theorem weighted_range (n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (fit : 67108864*p*min p (ticks n) ≤ n^2) :
    let t := min p (ticks n)
    ∃ H b : ℕ, 2 ≤ H ∧ p*t*H^2 ≤ n^2 ∧ n^2 ≤ 4194304*p*t*H^2 ∧
      b*n ≤ 16384*H*p ∧ GridFamily n p H b false ∧ SymGrid n p H b := by
  obtain ⟨ht,log,_⟩ := ticks_spec n hn
  suffices ShiftSupply n p (min p (ticks n)) by
    obtain ⟨H,b,a,l,u,c,g⟩ := this
    exact ⟨H,b,a,l,u,c,g,sym_grid g⟩
  rcases le_total p (ticks n) with d|d
  · rw [min_eq_left d] at fit ⊢
    have large : 8192*p ≤ n := by
      by_contra! h
      linarith only [Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0),fit]
    apply small_grid n p p hn hp hp le_rfl _ large
    simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  rw [min_eq_right d] at fit ⊢
  have fits : 4194304*p*ticks n ≤ n^2 := by linarith only [fit,Nat.zero_le (p*ticks n)]
  rcases le_total n (8192*p) with h|h
  · exact dense_grid n p _ hn hp ht log d h fits
  rcases le_total p ((ticks n)^3) with s|s
  · exact small_grid n p _ hn hp ht d s h
  exact appendix_grid n p _ hn hp ht log s h

theorem chord_range (external : Cited.lemma8Statement) :
    ∃ B C : ℕ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ n p : ℕ, 3 ≤ n → 1 ≤ p →
      C*p*ticks n ≤ n → ChordSupply n p (ticks n) B := by
  obtain ⟨a,r,ha,hr,vec⟩ := from_citation external
  let A := a*r^3
  have big : a ≤ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)
  have ap : 1 ≤ A := ha.trans big
  have vs : Vectors A r := by
    intro s hs
    obtain ⟨k,x,y,h,l,u⟩ := vec s hs
    exact ⟨k,x,y,h,l.trans (Nat.mul_le_mul_right _ big),u.trans (Nat.mul_le_mul_right _ big)⟩
  let B := 2048*A
  have bp : 1 ≤ B := ap.trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨B,4096*A*B^2,bp,Nat.mul_pos (Nat.mul_pos (by decide) ap) (Nat.pow_pos bp),?_⟩
  intro n p hn hp fit
  obtain ⟨ht,log,_⟩ := ticks_spec n hn
  rcases le_total (r^8*ticks n^4) p with le|le
  · exact rounded5 n p _ A r hn hp ht ap hr vs log le fit
  apply small_chord n p _ _ r B hn hp ht hr vs
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)) le
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show 8 ≤ 4096*A by omega)))).trans fit
end BH.Source
