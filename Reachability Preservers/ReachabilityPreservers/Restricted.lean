import ReachabilityPreservers.Elementary
import Mathlib.Data.Nat.Find

namespace ReachabilityPreservers.Parabola
variable {n p s q : ℕ}

theorem fifth (hn : 0 < n) (m : ℕ) : ∃ q : ℕ, n*q^5 ≤ m ∧ m < n*(q+1)^5 := by
  have ex : ∃ k : ℕ, m < n*(k+1)^5 := by
    refine ⟨m,?_⟩
    have z : m+1 ≤ (m+1)^5 := Nat.le_self_pow (by decide) _
    exact z.trans (Nat.le_mul_of_pos_left _ hn)
  let q := Nat.find ex
  refine ⟨q,?_,Nat.find_spec ex⟩
  cases h : q with
  | zero => simp
  | succ a =>
    have lt : a < Nat.find ex := by change a < q; omega
    exact le_of_not_gt (Nat.find_min ex lt)

theorem dimensions (range : n^4*s^6 ≤ p^9) (lo : n*q^5 ≤ p*s) :
    n^2*q^6 ≤ p^3 := by
  have t : n^4*(n*q^5)^6 ≤ p^6*p^9 := by
    calc
      _ ≤ n^4*(p*s)^6 := by gcongr
      _ = p^6*(n^4*s^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ range
  have u : (n^2*q^6)^5 ≤ (p^3)^5 := by
    calc
      _ = n^4*(n*q^5)^6 := by ring
      _ ≤ _ := t
      _ = _ := by ring
  by_contra! h
  exact u.not_gt (Nat.pow_lt_pow_left h (by decide))

theorem half_div {a b : ℕ} (h : b ≤ a) (hb : 0 < b) : a ≤ 2 * (a/b) * b := by
  have t : 1 ≤ a/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using h)
  have z := Nat.lt_div_mul_add (a := a) hb
  nlinarith [Nat.mul_le_mul_right b t]

theorem parametric (hp : 1 ≤ p) (sn : s ≤ n) (cap : p ≤ s*n)
    (range : n^4*s^6 ≤ p^9) (hq : 1 ≤ q) (lo : n*q^5 ≤ p*s)
    (reg : 10*p ≤ n*q) : ∃ m, Lower n p s m ∧ n*q ≤ 40*m := by
  let l := n*q/(10*p)
  have lp : 1 ≤ l := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using reg)
  have upper : 10*l*p ≤ n*q := by
    calc
      _ = l*(10*p) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  have lower : n*q ≤ 20*l*p := by
    apply (half_div reg (by omega)).trans
    change 2*l*(10*p) ≤ _
    exact le_of_eq (by ring)
  let h := l*q^2
  have hh : 0 < h := by unfold h; positivity
  have source : q*(2*h) ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = 2*l*p*q^3 := by unfold h; ring
      _ ≤ (n*q)*q^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n*q^4 := by ring
      _ ≤ n*q^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide))
      _ ≤ _ := lo
  have fit : (l*q)*(q*h) ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    calc
      _ = (l*p)^2*q^4 := by unfold h; ring
      _ ≤ (n*q)^2*q^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = n^2*q^6 := by ring
      _ ≤ p^3 := dimensions range lo
      _ = _ := by ring
  let w := p/(q*h)
  have wide : l*q ≤ w := (Nat.le_div_iff_mul_le (by positivity)).mpr fit
  have pairs : q*(w*h) ≤ p := by
    rw [← mul_assoc,mul_comm q w,mul_assoc]
    exact Nat.div_mul_le_self _ _
  have many : p ≤ 2*(q*(w*h)) := by
    have z := half_div (a := p) (b := q*h)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans fit) (by positivity)
    change p ≤ 2*w*(q*h) at z
    nlinarith
  have budget : q*(2*h)+(l+1)*(2*w*(2*h)) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hq
    have left : q*(2*h) ≤ 2*l*w*h := by
      have z : q ≤ w := (Nat.le_mul_of_pos_left _ lp).trans wide
      nlinarith [Nat.mul_le_mul_right h (z.trans (Nat.le_mul_of_pos_left w lp))]
    have right := Nat.mul_le_mul_right (2*w*(2*h)) (show l+1 ≤ 2*l by omega)
    calc
      _ ≤ (2*l*w*h + 2*l*(2*w*(2*h)))*q := Nat.mul_le_mul_right _ (Nat.add_le_add left right)
      _ = 10*l*(q*(w*h)) := by ring
      _ ≤ 10*l*p := Nat.mul_le_mul_left _ pairs
      _ ≤ _ := upper
  refine ⟨_,construction lp hh wide le_rfl budget source pairs sn cap,?_⟩
  nlinarith [Nat.mul_le_mul_left l many]

theorem theorem_six (hn : 2 ≤ n) (hp : 1 ≤ p) (hs : 1 ≤ s) (sn : s ≤ n)
    (cap : p ≤ s*n) (range : n^4*s^6 ≤ p^9) :
    ∃ m, Lower n p s m ∧ n^4*p*s ≤ (180*m)^5 := by
  obtain ⟨q,lo,hi⟩ := fifth (by omega : 0 < n) (p*s)
  have choose : ∃ m, Lower n p s m ∧ n*(q+1) ≤ 180*m := by
    by_cases h : q = 0
    · exact ⟨n-1,sparse hn hp hs sn cap,by rw [h]; simp; omega⟩
    by_cases reg : 10*p ≤ n*q
    · obtain ⟨m,g,b⟩ := parametric hp sn cap range (by omega) lo reg
      exact ⟨m,g,by nlinarith [Nat.le_mul_of_pos_right n (by omega : 0 < q)]⟩
    obtain ⟨m,g,b⟩ := dense hn sn cap
    exact ⟨m,g,by nlinarith [Nat.le_mul_of_pos_right n (by omega : 0 < q)]⟩
  obtain ⟨m,g,b⟩ := choose
  refine ⟨m,g,?_⟩
  calc
    _ = n^4*(p*s) := by ring
    _ ≤ n^4*(n*(q+1)^5) := Nat.mul_le_mul_left _ hi.le
    _ = (n*(q+1))^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_left b _

end ReachabilityPreservers.Parabola
