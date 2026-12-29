import EventCache
namespace DynamicSpanners.Events
open Finset Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

def setup (a n : ℕ) := three (root4 n) (root4 n^2 * scale a n) 2 (height n)
def width (a n : ℕ) := 2*root4 n^3 * scale a n
def size (a n : ℕ) := (3*height n+4)*(root4 n^2 * scale a n)*n
def limit (n : ℕ) := 2*4^height n
def price (W : ℕ) := unit W + W + 16
def budget (a n : ℕ) := width a n + 1 + price (width a n) * limit n

/-- One top-level membership search, a second group walk for the index,
and a fixed allowance per dispatch for a sorted script of at most four entries. -/
def bill {α : Type*} (W : ℕ) (z : Result α) :=
  W+1+z.work+(W+16)*z.calls

theorem widths_three {q k : ℕ} (qp : 1 ≤ q) (kp : 1 ≤ k) (z l : ℕ) :
    widths (2*q*k) (three q k z l) := by
  have kq : k ≤ 2*q*k := Nat.le_mul_of_pos_left k (by omega)
  have lq : q ≤ 2*q*k := le_trans (by omega : q ≤ 2*q) (Nat.le_mul_of_pos_right _ kp)
  induction l generalizing z with
  | zero => exact kq
  | succ i ih =>
    rw [three]
    split
    · exact kq
    · exact ⟨(Nat.div_le_self ..).trans lq,Nat.mul_le_mul_right k
        ((Nat.div_le_self ..).trans (by omega)),ih _⟩

theorem settings {a n : ℕ} (large : 16*(a+7) ≤ n.log2) :
    (setup a n).Fits n ∧ (setup a n).Bounded (width a n) n ∧
    widths (width a n) (setup a n) ∧
    (setup a n).factor ≤ limit n ∧ (setup a n).views ≤ height n * root4 n + 1 ∧
    (setup a n).budget .three .three n (draws n (samples a n)) ≤ size a n := by
  obtain ⟨nq,_,xh,_,hq,hp,deep,_,_⟩ := arithmetic large (T:=0) (Nat.zero_le _)
  let q := root4 n
  let h := scale a n
  have cap : n * 2 ≤ q*q*(q^2*h) :=
    (Nat.mul_le_mul nq hp).trans (le_of_eq (by unfold q h; ring))
  obtain ⟨fit,bd⟩ := three_fit (by decide : 0 < 2) deep cap
  have sizes := three_budget nq xh hq hp 2 (height n)
  have qp : 1 ≤ q := by unfold q; omega
  have kp : 1 ≤ q^2*h := Nat.mul_pos (Nat.pow_pos qp) (by unfold h; omega)
  have w := widths_three qp kp 2 (height n)
  have eq : 2*q*(q^2*h) = width a n := by unfold width q h; ring
  change Bounded (2*q*(q^2*h)) _ _ at bd
  rw [eq] at bd w
  exact ⟨fit,bd,w,Nat.le_of_succ_le sizes.2.2,sizes.2.1,sizes.1⟩

theorem limits {a n : ℕ} (large : 16*(a+7) ≤ n.log2) :
    size a n ^ 2 ≤ 64*(3*height n+4)^2*n^3*samples a n ∧
    (budget a n * logWidth n)^4 ≤
      896^4 * 16^5 * (a+7)^2 * n^3 * logWidth n ^ 14 := by
  obtain ⟨_,qn,_,hx,_,hp,_,f,_⟩ := arithmetic large (T:=0) (Nat.zero_le _)
  let q := root4 n
  let h := scale a n
  let x := samples a n
  let L := logWidth n
  have sz : q^4*h^2 ≤ 16*n*(4*x) := Nat.mul_le_mul qn hx
  have w : width a n ^ 4 ≤ 16^5*n^3*x^2 := by
    calc
      _ = 16*((q^4)^3*(h^2)^2) := by unfold width q h; ring
      _ ≤ 16*((16*n)^3*(4*x)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left qn _) (Nat.pow_le_pow_left hx _))
      _ = _ := by ring
  have wp : 1 ≤ width a n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))) (by omega)
  have lp : 1 ≤ limit n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have tot : budget a n ≤ 896 * width a n * L^2 := by
    have m := Nat.mul_le_mul_left (width a n) lp
    have u : 64 * limit n ≤ 64 * (width a n * limit n) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ wp)
    have v : limit n ≤ 8*L^2 := by unfold limit L; omega
    have z := Nat.mul_le_mul_left (width a n) v
    unfold budget price unit
    rw [show 896*width a n*L^2 = 112*(width a n*(8*L^2)) by ring]
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    simp only [Nat.mul_assoc,Nat.mul_one] at *
    omega
  constructor
  · calc
      _ = (3*height n+4)^2*n^2*(q^4*h^2) := by unfold size q h; ring
      _ ≤ (3*height n+4)^2*n^2*(16*n*(4*x)) := Nat.mul_le_mul_left _ sz
      _ = _ := by unfold x; ring
  · apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right (logWidth n) tot) 4).trans
    calc
      _ = (896^4 * L^12) * width a n ^ 4 := by unfold L; ring
      _ ≤ (896^4 * L^12) * (16^5*n^3*x^2) := Nat.mul_le_mul_left _ w
      _ = _ := by unfold L x samples; ring

end DynamicSpanners.Events
