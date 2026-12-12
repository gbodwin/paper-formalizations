import LightEFTSpanners.CorrectedProbeDimensions

/-! Charge coefficient construction, pair classification and the
actual integer solver. Pad connectivity computations to n augmentations
on the non-saturated branch. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Raw SeedBudget StrictLP StrictLP.Meter
variable {n m b q T : ℕ} {xs : List (Row n)} {F : Finset (Key n)} {e : Key n}

def forms (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (e : Key n) (T : ℕ) :=
  constraints (ExecutableVoting.graph (keys xs)) (q+1) (keys xs) (integer xs) (xs.length+1) F e T

def allFlows (n m : ℕ) := 16+(n+1)*(n+1)*(32 + Pack.Meter.querySlots n m n)
def build (n m : ℕ) :=
  allFlows n m + 64*(count n+1)*(dim n+1)*(n+m+1)^2
def probeSlots (n m b : ℕ) :=
  build n m + testSlots (dim n) (count n) (dim n) (fuel n m b)

def ask (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (e : Key n) (T : ℕ) :=
  let z := StrictLP.Meter.check (columns n) none (boundA xs q T) (denom xs) (forms xs q F e T)
  (z.1,build n xs.length + z.2)

theorem ask_eq (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (e : Key n) (T : ℕ) :
    (ask xs q F e T).1 = query xs q F e T :=
  (check_spec (columns n) none (boundA xs q T) (denom xs) (forms xs q F e T)).1

set_option maxHeartbeats 1000000 in
theorem test_mono {d d' r r' l l' R R' : ℕ} (hd : d ≤ d') (hr : r ≤ r') (hl : l ≤ l')
    (hR : R ≤ R') : testSlots d r l R ≤ testSlots d' r' l' R' := by
  unfold testSlots initSlots loopSlots passSlots changeSlots stepSlots
  dsimp only
  unfold StrictLP.Meter.prepare trailSlots scan direct
  gcongr

theorem ask_slots (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n)
    (ht : T ≤ maxT xs) :
    (ask xs q F e T).2 ≤ probeSlots n xs.length b := by
  have hh := (check_spec (columns n) none (boundA xs q T) (denom xs) (forms xs q F e T)).2
  have hr : (forms xs q F e T).length + 1 ≤ count n := count_bound
  exact Nat.add_le_add_left (hh.trans (test_mono (dim_bound n) hr (columns_length n).le
    (fuel_bound hv hb hq ht))) _

def ValidRegisters (xs : List (Row n)) (q b : ℕ) :=
  ∀ F ⊆ keys xs, ∀ e T, T ≤ maxT xs →
    Safe (heightBits n xs.length b)
      (limit (Fintype.card (Col n)) (exponent (Col n) (boundA xs q T) (denom xs)))
      (system none (denom xs) (forms xs q F e T))

theorem safe_all (hv : Valid xs) (hb : Encoded xs b) (hq : q+1 ≤ n) : ValidRegisters xs q b := by
  intro F hf e T ht
  have hh := initial_bound hv hb hq ht
  have hs : Narrow (forms xs q F e T) (boundA xs q T) := matrix_bound hf
  have hz : radius (boundA xs q T) (denom xs) ≤ 2^initial n xs.length b := by omega
  apply safe (system_size hs none hz)
  have hR := fuel_bound hv hb hq ht
  have hd := dim_bound n
  unfold heightBits multiplier gridSize
  gcongr

theorem operands_all {a : Fin ((forms xs q F e T).length + 1) → Col n → ℤ}
    (h : Sized a (heightBits n xs.length b)) :
    Operands a (2^baseBits (dim n) (count n) (heightBits n xs.length b)) := by
  apply operands h (dim_bound _)
  rw [Fintype.card_fin]
  exact count_bound

end LightEFTSpanners.SeedMatrix.Meter
