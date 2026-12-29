import SharpThreshold
namespace DynamicSpanners.Sharp
open Finset

/-- Arbitrarily large orders and constants. Width and both thresholds can
be taken in the legal range, including the ceiling of the printed 3.7 choice. -/
theorem unbounded (C N : ℕ) : ∃ l s d b : ℕ, 128 ≤ l ∧ C ≤ L l ∧ N ≤ order l ∧
    Rounds l (P l) s ∧ Rounds l (Q l) d ∧ d < s ∧ s ≤ order l ∧
    1 ≤ b ∧ b ≤ order l ∧ (b-1)^3 < (order l*L l)^2 ∧ (order l*L l)^2 ≤ b^3 := by
  let l := 128+C+N
  have big : 128 ≤ l := by unfold l; omega
  have a := length_le big
  have nl : L l < order l := Nat.lt_two_pow_self
  have c : C ≤ L l := by unfold l at *; omega
  have high : N ≤ order l := by unfold l at *; omega
  obtain ⟨s,ws⟩ := rounding_exists l (P l)
  obtain ⟨d,wd⟩ := rounding_exists l (Q l)
  have small := balance big ws wd
  have side := width_small big small.1
  have pos := wd.1
  have exp : L l^2 ≤ order l := by
    unfold L order
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := (slack big).1
    omega
  have ok : (order l*L l)^2 ≤ order l^3 := by
    rw [Nat.mul_pow,show order l^3=order l^2*order l from Nat.pow_succ _ 2]
    exact Nat.mul_le_mul_left _ exp
  have ex : ∃ b : ℕ, (order l*L l)^2 ≤ b^3 := ⟨_,ok⟩
  let b := Nat.find ex
  have g : (order l*L l)^2 ≤ b^3 := Nat.find_spec ex
  have bp : 1 ≤ b := by
    have pp : 0 < (order l*L l)^2 := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
    by_contra! bad
    rw [show b=0 by omega] at g
    omega
  exact ⟨l,s,d,b,big,c,high,ws,wd,by omega,by omega,bp,Nat.find_min' ex ok,
    Nat.lt_of_not_ge (Nat.find_min ex (show b-1<b by omega)),g⟩

/-- Apply any per-group 3.6 solver on a successful outcome of the
printed union recipe. No hitting-set or implementation assumption. -/
theorem grouped44 {l C s d : ℕ} (big : 128 ≤ l) (c : C ≤ L l)
    (ws : Rounds l (P l) s) (wd : Rounds l (Q l) d) :
    let m := 4 * 2^(L l-3)
    let t := (m+s-1)/s
    let gs := firstFit m t s
    ∀ (a r : Graph (Side m) → Graph (Side m)) (H : Graph (Side m)),
      (∀ g ∈ gs, ∃ z, Partial 5 d z g (a g) (r g)) → Sub (combine (gs.map a)) H →
      C^3 * order l^4 * L l^2 * l^3 < H.card^3 := by
  intro m t gs a r H good keep
  obtain ⟨n,_,_,_,pack,len,eq,_⟩ := reached44 big c ws wd
  have half : 2*m = order l := by rw [even_order big]; unfold m; omega
  have sw := width_small big (balance big ws wd).1
  obtain ⟨_,cl⟩ := count ws.1 (show s ≤ m by omega)
  obtain ⟨inside,deg⟩ := from_partial a r good keep
  have cg : combine gs = halves m := eq
  apply failure44 big c ws wd n half _ _ pack _ inside deg
  · rw [cg,halves_size]
  · rw [cg]; exact halves_simple _
  · rw [show gs.length = t from len]; exact cl

end DynamicSpanners.Sharp
