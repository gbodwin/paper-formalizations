import SearchCost
import BlockSize
import SelectorTime
import SuppliedChoice
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Algorithmic Algorithmic.Fast Algorithmic.Quad Algorithmic.Arithmetic Calibrated

variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ ε C : ℝ} {Q : Mat V → Cut V} {κ a s b : ℕ}

def oracleBits (n b : ℕ) := residualSize n b (n^2) (trials n)
theorem uniform_calls (ha : ∀ p, Bits b (A p)) (ht : Bits b τ)
    (r t : ℕ) (hr : r ≤ Fintype.card V ^ 2) (htm : t < trials (Fintype.card V)) :
    let z := state A τ Q (certificate Q κ) r t
    ∀ M ∈ Arithmetic.calls A τ Q z r, ∀ p, Bits (oracleBits (Fintype.card V) b) (M p) := by
  intro z M h p
  apply (Cost.calls Q κ ha ht r t M h p).mono
  unfold oracleBits residualSize weightSize playSize listSize
  gcongr

def playMax (n j : ℕ) := playSize n (innerBudget n j) (4*n*j)
def certMax (n j : ℕ) := j+playMax n j+n+1+(j+0+1)
theorem chooseBits (M : Mat V) (P : ℝ) (j : ℕ) (i : V) :
    Bits (certMax (Fintype.card V) j) (Quad.choose M P j i) := by
  let n := Fintype.card V
  have hu : Bits n (Learn.unif V i) :=
    ((Bits.one (b := 0)).div (Bits.nat (le_refl n))).mono (by omega)
  have hu' : Bits (certMax n j) (Learn.unif V i) := hu.mono (by unfold certMax; omega)
  unfold Quad.choose
  split
  · exact hu'
  split
  · rename_i h
    let t := (Quad.good M P j).min' h
    have g : t ≤ innerBudget n j := (mem_range.mp (mem_filter.mp ((Quad.good M P j).min'_mem h)).1).le
    have p : Bits (playMax n j) (history M P j t i) := by
      apply (plays (inner M P j) t i).mono
      unfold playMax playSize Quad.bound
      change t*(4*n*j)+n*(t*(4*n*j)+1)+n ≤ _
      gcongr
    exact (((Bits.nat (le_refl j)).mul p).add hu).div
      ((Bits.nat (le_refl j)).add (Bits.one (b := 0)))
  · exact hu'

theorem updateBits (r t : ℕ) (i : V) :
    let z := state A τ Q (certificate Q κ) r t
    let M := had A (trial A τ Q z r).F
    let n := Fintype.card V
    Bits (certMax n (8*κ) + weightSize n t) (certificate Q κ M i / weights z i) :=
  (chooseBits _ _ _ _).div (weighted _ _ _ _ _)

def distSize (n w : ℕ) := w+w+(w+w)+1 + n*(w+w+(w+w)+1+1)

omit [Nonempty V] in
theorem normalized {v : X V} {w : ℕ} (hv : ∀ i, Bits w (v i)) (i : V) :
    Bits (distSize (Fintype.card V) w) (Quad.dist v i) := by
  have g (k : V) : Bits (w+w+(w+w)+1) (Quad.sq v k) := by
    simp only [Quad.sq,pow_two]
    exact ((hv _).mul (hv _)).add ((hv _).mul (hv _))
  exact (g i).div (Bits.sum g)

theorem bounded_checks (ha : ∀ p, Bits b (A p)) (ht : Bits b τ)
    (r t : ℕ) (hr : r ≤ Fintype.card V ^ 2) (htm : t < trials (Fintype.card V)) :
    let z := state A τ Q (certificate Q κ) r t
    let n := Fintype.card V
    let j := 8*κ
    ∀ M ∈ Arithmetic.calls A τ Q z r,
    let P := |rect M (Q M)|
    ∀ k < innerBudget n j, ∀ v, check M P j (history M P j k) = some v →
    ∀ i, Bits (4*n*j + distSize n (witnessBits n (oracleBits n b) j (innerBudget n j)))
      (Quad.bound V j * Quad.dist v i) := by
  intro z n j M h P k hk v e i
  have g := uniform_calls (Q := Q) (κ := κ) ha ht r t hr htm M h
  have w := (checkSize g Q j k).2.2 v e
  have u (p) : Bits (witnessBits n (oracleBits n b) j (innerBudget n j)) (v p) := by
    apply (w p).mono
    unfold witnessBits
    dsimp only
    have mono : diagonal n (oracleBits n b) j k ≤ diagonal n (oracleBits n b) j (innerBudget n j) := by
      unfold diagonal playSize
      gcongr
    have mm : stored n (oracleBits n b) (diagonal n (oracleBits n b) j k) ≤
        stored n (oracleBits n b) (diagonal n (oracleBits n b) j (innerBudget n j)) := by
      unfold stored width minorBits polar bilinear
      gcongr
    unfold outSize polar bilinear
    gcongr
  exact (Bits.nat (le_refl _)).mul (normalized u i)

/-- Search, preprocessing and DP in one bound. T is the price of a primitive
in the chosen indexed representation and U the price of an ordinary cut
query. This counts the conservative schedule, even for lengths never reached. -/
theorem simple (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ)
    (ha : RatVec A) (hr : ε ∈ R)
    (hn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (hu : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C) (T U : ℕ) :
    let n := Fintype.card V
    let δ := tol κ ε (m A)
    let res := (scan A δ Q κ n).1
    Ratio.schemes A ε (ε*m A/2) (DPTime.evaluate A res).1 ∧
    schedule A δ Q κ n T U + T * DPTime.work res ≤
      DPTime.bound n (Fast.factor κ a) ⌈2/ε⌉₊ 0 (searchBudget n κ T U) (T*DPTime.slot n) := by
  intro n δ res
  have h := DPTime.fast_total vec hk hq ha hr hn hz hm he hu pa hc hs pr (searchBudget n κ T U) T
  unfold res
  rw [fastEq]
  exact ⟨h.1,(Nat.add_le_add_right (schedule_le A δ Q κ n T U
    (Nat.le_self_pow (by decide) n)) _).trans h.2⟩

theorem withLoops (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (bin : Loops.Binary A)
    (hr : ε ∈ R) (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 ≤ C) (ha : 0 < a)
    (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) (T U : ℕ) :
    let n := Fintype.card V
    let δ := tol κ (ε/2) (m A)
    let setup := if Loops.useDP A then schedule A δ Q κ n T U else T*updateWork n
    Ratio.schemes A ε (ε*m A/4) (DPTime.evaluateLoops A Q κ ε).1 ∧
    setup + T * DPTime.loopWork A Q κ ε ≤
      DPTime.bound n (Fast.factor κ a) ⌈4/ε⌉₊ (2^⌈128*(2*C)^2⌉₊)
        (searchBudget n κ T U) (T*DPTime.slot n) := by
  intro n δ setup
  have h := DPTime.loops_total vec hk hq bin hr he hu hc ha factorA hs pr (searchBudget n κ T U) T
  refine ⟨h.1,(Nat.add_le_add_right ?_ _).trans h.2⟩
  unfold setup
  split
  · exact schedule_le A δ Q κ n T U (Nat.le_self_pow (by decide) n)
  · exact Nat.le_add_right _ _

end GraphRegularity.Cost
