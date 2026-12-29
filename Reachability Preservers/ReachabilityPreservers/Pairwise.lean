import ReachabilityPreservers.Box
import ReachabilityPreservers.Restricted

namespace ReachabilityPreservers.Directions
open Parabola

theorem bracket (a d m : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∃ x : ℕ, a*x^d ≤ m ∧ m < a*(x+1)^d := by
  have ex : ∃ k : ℕ, m < a*(k+1)^d := by
    refine ⟨m,?_⟩
    exact (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ ha)
  let x := Nat.find ex
  refine ⟨x,?_,Nat.find_spec ex⟩
  cases h : x with
  | zero => simp [zero_pow hd.ne']
  | succ j => exact le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by change j < x; omega))

def slack (r : ℕ) := 36+16*4^r
def loss (r : ℕ) := (factor r)^2 * 2^r * slack r

variable {r n p u v : ℕ}
theorem central (nu : factor r * u^(r+2) ≤ n)
    (pv : v^(r+1) ≤ p) (cap : p ≤ n*n)
    (uv : u ≤ v) (vu : v < u^2) :
    ∃ m, Lower n p n m ∧ (u+1)^2*v^r ≤ slack r*m := by
  have hu : 1 ≤ u := by by_contra! z; have : u = 0 := by omega
                        simp [this] at vu
  let q := v/u
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hu).mpr (by simpa using uv)
  have qu : q ≤ u := by
    have z : q*u ≤ v := Nat.div_mul_le_self _ _
    nlinarith
  let l := u/q
  have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hq).mpr (by simpa using qu)
  have h : l*q ≤ u := Nat.div_mul_le_self _ _
  have a : l*q^2 ≤ v := by
    calc
      _ = l*q*q := by ring
      _ ≤ u*q := Nat.mul_le_mul_right _ h
      _ ≤ _ := Nat.mul_div_le _ _
  have b : v ≤ 4*(l*q^2) := by
    calc
      _ ≤ 2*q*u := half_div uv hu
      _ ≤ 2*q*(2*l*q) := Nat.mul_le_mul_left _ (half_div qu hq)
      _ = _ := by ring
  have c : u+1 ≤ 4*(l*q) := by have s : u ≤ 2*l*q := half_div qu hq; nlinarith
  refine ⟨_,Directions.construction r l q hl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans nu)
    ((Nat.pow_le_pow_left a _).trans pv) cap,?_⟩
  calc
    _ ≤ (4*(l*q))^2*(4*(l*q^2))^r := Nat.mul_le_mul (Nat.pow_le_pow_left c _) (Nat.pow_le_pow_left b _)
    _ = (16*4^r)*(l*(l*q^2)^(r+1)) := by rw [mul_pow 4 (l*q^2),pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slack; omega)

theorem regimes (hn : 2 ≤ n) (hp : 1 ≤ p) (cap : p ≤ n*n)
    (nu : factor r * u^(r+2) ≤ n) (pv : v^(r+1) ≤ p) (hv : 1 ≤ v) :
    ∃ m, Lower n p n m ∧ (u+1)^2*v^r ≤ slack r*m := by
  by_cases h : u^2 ≤ v
  · obtain ⟨m,g,b⟩ := dense hn le_rfl cap
    refine ⟨m,g,?_⟩
    have z : (u+1)^2 ≤ 4*v := by
      by_cases t : u = 0
      · rw [t]; simp; omega
      nlinarith
    calc
      _ ≤ 4*v*v^r := Nat.mul_le_mul_right _ z
      _ = 4*v^(r+1) := by rw [pow_succ]; ring
      _ ≤ 4*p := Nat.mul_le_mul_left _ pv
      _ ≤ 36*m := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slack; omega)
  rcases le_total u v with t|t
  · exact central nu pv cap t (lt_of_not_ge h)
  refine ⟨n-1,sparse hn hp (by omega) le_rfl cap,?_⟩
  have fac : 0 < factor r := by unfold factor; positivity
  calc
    _ ≤ (2*u)^2*u^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left t _)
    _ = 4*u^(r+2) := by rw [pow_add]; ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ fac).trans nu)
    _ ≤ 8*(n-1) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slack; omega)

theorem scale (nu : n ≤ factor r * (u+1)^(r+2)) (pv : p ≤ (2*v)^(r+1))
    {m : ℕ} (b : (u+1)^2*v^r ≤ slack r*m) :
    n^(2*(r+1))*p^(r*(r+2)) ≤ (loss r*m)^((r+1)*(r+2)) := by
  let D := (r+1)*(r+2)
  have fac : 0 < factor r := by unfold factor; positivity
  have h : r+1 ≤ D := by unfold D; nlinarith
  calc
    _ ≤ (factor r * (u+1)^(r+2))^(2*(r+1))*((2*v)^(r+1))^(r*(r+2)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left nu _) (Nat.pow_le_pow_left pv _)
    _ = ((factor r)^2)^(r+1)*((2^r)*((u+1)^2*v^r))^D := by
      simp only [D,mul_pow,← pow_mul]
      ring
    _ ≤ ((factor r)^2)^D*((2^r)*(slack r*m))^D :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) h)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ b) _)
    _ = _ := by rw [← mul_pow]; unfold loss D; congr 1; ring

theorem theorem_five (d : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) (hp : 1 ≤ p) (cap : p ≤ n*n) :
    ∃ m, Lower n p n m ∧ n^(2*d)*p^((d-1)*(d+1)) ≤ (loss (d-1)*m)^(d*(d+1)) := by
  cases d with
  | zero => omega
  | succ r =>
    have fac : 0 < factor r := by unfold factor; positivity
    obtain ⟨u,nu,un⟩ := bracket (factor r) (r+2) n fac (by omega)
    obtain ⟨v,pv,vp⟩ := bracket 1 (r+1) p (by omega) (by omega)
    rw [one_mul] at pv vp
    have hv : 1 ≤ v := by
      by_contra! t
      have eq : v = 0 := by omega
      simp [eq] at vp
      omega
    obtain ⟨m,g,b⟩ := regimes hn hp cap nu pv hv
    exact ⟨m,g,scale un.le (vp.le.trans (Nat.pow_le_pow_left (by omega) _)) b⟩

end ReachabilityPreservers.Directions
