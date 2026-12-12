import LightEFTSpanners.CorrectedSolverRegisters

/-! A priori dimensions, threshold heights and solver fuel for every
call of the binary search on one input. The bounds depend on n, m
and the bit lengths, including when all weights vanish. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Flow Raw SeedBudget StrictLP SimpleGraph
variable {n m q b H T : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
  {E F : Finset (Key n)} {w : Key n → ℕ} {e : Key n}

def dim (n : ℕ) := 1+n^2+n^4
def count (n : ℕ) := 3+n^2+n^2*(3*n^2+n+1)

theorem dim_bound (n : ℕ) : Fintype.card (Col n) ≤ dim n := by
  unfold Col
  rw [Fintype.card_option]
  have h := variable_count n
  unfold dim Key; unfold V at *
  omega

theorem pairs_length (n : ℕ) : (pairs n).length = n^2 := by
  change ((List.finRange n) ×ˢ (List.finRange n)).length = _
  simp [pow_two,List.length_product]

theorem columns_length (n : ℕ) : (columns n).length = dim n := by
  simp [columns,allKeys,List.length_flatMap,pairs_length,dim]
  ring

theorem flat_bound {A B : Type} {f : A → List B} (l : List A) {d : ℕ}
    (h : ∀ a, (f a).length ≤ d) : (l.flatMap f).length ≤ l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have hh := h a
    omega

theorem commodity_length (a b : V n) :
    (commodity G q F a b).length ≤ 3*n^2+n+1 := by
  unfold commodity
  split_ifs <;> simp [cell,List.length_flatMap,pairs_length]; omega

theorem count_bound : (constraints G q E w H F e T).length+1 ≤ count n := by
  have h := flat_bound (f:=fun p => commodity G q F p.1 p.2) (pairs n)
    (fun p => commodity_length p.1 p.2)
  rw [pairs_length] at h
  simp only [constraints,List.length_append,List.length_cons,List.length_nil,List.length_map,
    allKeys,pairs_length,count]
  omega

def coeff (n m : ℕ) := 2*(m+1)*allowance n + 4*(m+1)+m+3*n+10
def initial (n m b : ℕ) := (coeff n m * coeff n m + 3) + (digitsBound m b + digitsBound m b)
def fuel (n m b : ℕ) := limit (dim n) (dim n + initial n m b * 2)
def heightBits (n m b : ℕ) :=
  initial n m b + fuel n m b * multiplier (dim n) (8*dim n*dim n)
def top (xs : List (Row n)) := ceiling (xs.map Row.key) (integer xs)
def maxT (xs : List (Row n)) := (xs.length+1)*top xs + xs.length
def boundA (xs : List (Row n)) (q T : ℕ) :=
  T + 3*((xs.length+1)*paid (integer xs) (keys xs)) + 2*(q+1) + n + 5
def denom (xs : List (Row n)) := precision (keys xs) (integer xs) (xs.length+1)

theorem radius_bound {P U : ℕ} (ht : T ≤ (m+1)*(2*U)+m) (hq : q+1 ≤ n)
    (hu : 2*U < P) :
    radius (T+3*((m+1)*U)+2*(q+1)+n+5) (1+2*((m+1)*U)*allowance n)+1 <
      2^(coeff n m * coeff n m + 3) * (P*P) := by
  have hp : 1 ≤ P := by omega
  have h1 : (m+1)*(2*U) ≤ (m+1)*P := Nat.mul_le_mul_left _ hu.le
  have h2 : (m+1)*U ≤ (m+1)*P := Nat.mul_le_mul_left _ (by omega)
  have h3 : (m+3*n+5)*1 ≤ (m+3*n+5)*P := Nat.mul_le_mul_left _ hp
  have h4 := Nat.mul_le_mul_right (allowance n) h2
  have ha : T+3*((m+1)*U)+2*(q+1)+n+5 ≤ coeff n m * P := by
    unfold coeff
    nlinarith [Nat.zero_le (2*(m+1)*allowance n*P)]
  have hd : 1+2*((m+1)*U)*allowance n ≤ coeff n m * P := by
    unfold coeff
    nlinarith
  have hl := Nat.mul_le_mul hd ha
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
  unfold radius
  nlinarith [show 1 ≤ P*P by exact Nat.mul_pos hp hp]

variable {xs : List (Row n)}

theorem initial_bound (hv : Valid xs) (hb : Encoded xs b)
    (hq : q+1 ≤ n) (ht : T ≤ maxT xs) :
    radius (boundA xs q T) (denom xs) + 1 < 2^initial n xs.length b := by
  rw [initial,pow_add,pow_add 2 (digitsBound xs.length b)]
  exact radius_bound (m:=xs.length) (U:=paid (integer xs) (keys xs)) ht hq (ceiling_digits hv hb)

theorem fuel_bound (hv : Valid xs) (hb : Encoded xs b)
    (hq : q+1 ≤ n) (ht : T ≤ maxT xs) :
    limit (Fintype.card (Col n)) (exponent (Col n) (boundA xs q T) (denom xs)) ≤
      fuel n xs.length b := by
  have hh := initial_bound hv hb hq ht
  have hl := (Nat.log2_lt (show radius (boundA xs q T) (denom xs) + 1 ≠ 0 by omega)).mpr hh
  have hd := dim_bound n
  unfold fuel limit exponent
  gcongr
  omega

end LightEFTSpanners.SeedMatrix.Meter
