import Directed.States
namespace Directed.Cost
open Program Witness Finset

def multiplier (n m D : ℕ) : ℕ := 96*4^m*n*(D+1)*2^(4*m)
def tariff (n m D P : ℕ) := P*multiplier n m D
def units (Q h r : ℕ) := Q*h*r

/-- Exact fraction for the parameter F used by construct. -/
theorem fee_ratio {P Q : ℕ} (hp : 0 < P) (hq : 0 < Q) (n m D h r : ℕ) :
    let L := (P:ℚ)/Q
    96*((4:ℚ)^m*(1/L))*n*(D+1:ℚ)*2^(4*m) / (h*r*(1/L)^2)
      = (tariff n m D P:ℚ) / units Q h r := by
  dsimp only [tariff,multiplier,units]
  push_cast
  by_cases hh : h = 0
  · simp [hh]
  by_cases hr : r = 0
  · simp [hr]
  field_simp

variable {V J : Type} [Fintype V] [Fintype J] {w d : J → V → ℚ}
    {U : Finset V} {H : Finset (V × V)} {P R u t a g : ℕ}

omit [Fintype V] in
theorem pair_test {x y : V} (hp : 0 < P) (ht : 0 < t) (_hu : 0 < u)
    (ha : mass U w * P = (a:ℚ)) (hg : value d x y * P = (g:ℚ)) :
    mass U w / ((t:ℚ)/u) < value d x y ↔ a*u < g*t := by
  have eq : mass U w / ((t:ℚ)/u) < value d x y ↔
      (mass U w*P)*u < (value d x y*P)*t := by field_simp
  rw [eq,ha,hg]
  norm_cast

omit [Fintype V] in
theorem accept_test (ht : 0 < t) (_hu : 0 < u) (hw : 0 < mass U w) (p : J × ℚ) :
    accept U w d (mass U w / ((t:ℚ)/u)) H p ↔
      (hit U (w p.1) (d p.1) p.2).card * H.card * u <
      2*t*(covers H (d p.1) p.2).card := by
  rw [accept,decide_eq_true_eq]
  have aux (i j k : ℕ) : (i:ℚ)*j*(mass U w / ((t:ℚ)/u)) < 2*mass U w*k ↔
      i*j*u < 2*t*k := by
    have he : (i:ℚ)*j*(mass U w / ((t:ℚ)/u)) < 2*mass U w*k ↔
        (i:ℚ)*j*u < 2*t*k := by field_simp
    rw [he]; norm_cast
  exact aux _ _ _

theorem scale_fee (n b : ℕ) {P Q h r : ℕ} (hp : P ≤ 2^b) (hq : Q ≤ P)
    (hh : h ≤ n) (hr : r ≤ h) :
    tariff n (depth n) (depth n^2) P ≤ radix n b ^ 6 ∧ units Q h r ≤ radix n b ^ 3 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := scale_bounds n b
  have hn : n ≤ radix n b := by omega
  let z := radix n b
  constructor
  · unfold tariff multiplier
    calc
      _ ≤ z*(z*z*z*z*z) := Nat.mul_le_mul (hp.trans h1)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h4) hn) h6) h5)
      _ = _ := by unfold z; ring
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (hq.trans (hp.trans h1)) (hh.trans hn))
      (hr.trans (hh.trans hn))).trans_eq (by ring)

theorem bounded_decisions (hn : Fintype.card V ≤ R) (hj : Fintype.card J ≤ R^2)
    (h2 : 2 ≤ R) (hp : P ≤ R)
    (hw : ∀ i x, Grid P (R^2) (w i x)) (hd : ∀ i x, Grid P P (d i x))
    (ht : t ≤ R^6) (hu : u ≤ R^3) (x y : V) (p : J × ℚ) :
    ∃ a g : ℕ, mass U w * P = (a:ℚ) ∧ value d x y * P = (g:ℚ) ∧
      a*u ≤ R^8 ∧ g*t ≤ R^9 ∧
      (hit U (w p.1) (d p.1) p.2).card * H.card * u ≤ R^6 ∧
      2*t*(covers H (d p.1) p.2).card ≤ R^9 := by
  obtain ⟨a,ha,e⟩ := mass_grid U hw
  obtain ⟨g,hg,f⟩ := value_grid hd x y
  have hH : H.card ≤ R^2 := (card_le_univ H).trans (by rw [Fintype.card_prod,sq]; gcongr)
  have hi := (card_le_univ (hit U (w p.1) (d p.1) p.2)).trans hn
  have hc := (card_le_card (show covers H (d p.1) p.2 ⊆ H from filter_subset ..)).trans hH
  refine ⟨a,g,e,f,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul (ha.trans (Nat.mul_le_mul hj (Nat.mul_le_mul hn le_rfl))) hu).trans_eq (by ring)
  · exact (Nat.mul_le_mul (hg.trans (Nat.mul_le_mul hj hp)) ht).trans_eq (by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hi hH) hu).trans_eq (by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul h2 ht) hc).trans_eq (by ring)
end Directed.Cost
