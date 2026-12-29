import WordBound
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ b : ℕ}

def encoded (N : V × V → ℚ) := Fintype.card V +
  ∑ p, ((N p).num.natAbs.log2+1+1+((N p).den.log2+1))

/-- Only the cost at an actual rational input is constrained. Correctness
of the returned rectangle has its own, independent oracle interface. -/
def PolynomialOracle (cost : Mat V → ℕ) (β : ℕ) :=
  ∀ N : V × V → ℚ, cost (fun p => (N p:ℝ)) ≤ price β (encoded N)

def metered (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ k T : ℕ) (cost : Mat V → ℕ) :=
  T*updateWork (Fintype.card V) +
    ∑ r ∈ Icc 1 k, ∑ t ∈ range (outerScan A τ Q κ r).2,
      let z := state A τ Q (certificate Q κ) r t
      trialWork A τ Q κ r t T 0 + ((Arithmetic.calls A τ Q z r).map cost).sum

theorem meter_le {cost : Mat V → ℕ} {β : ℕ} (hc : PolynomialOracle cost β)
    (ha : ∀ p, Bits b (A p)) (ht : Bits b τ)
    (k T : ℕ) (hk : k ≤ Fintype.card V^2) :
    let n := Fintype.card V
    metered A τ Q κ k T cost ≤ searchBudget n κ T (price β (inputSize n b + n)) := by
  intro n
  let U := price β (inputSize n b + n)
  apply le_trans _ (schedule_le A τ Q κ k T U hk)
  unfold metered schedule
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro t htm
  let z := state A τ Q (certificate Q κ) r t
  let L := Arithmetic.calls A τ Q z r
  have ht' := (mem_range.mp htm).trans_le (show (outerScan A τ Q κ r).2 ≤ trials n from visits _ _ _ _)
  have one (M) (h : M ∈ L) : cost M ≤ U := by
    obtain ⟨N,e,g⟩ := (bitCost (κ := κ) (Q := Q) 1 β 1 ha ht).2 r
      ((mem_Icc.mp hr).2.trans hk) t ht' M h
    have f : (fun p => (N p:ℝ)) = M := funext e
    rw [← f]
    apply (hc N).trans
    exact Nat.pow_le_pow_left (Nat.add_le_add_right
      (by unfold encoded n; rw [add_comm]; exact Nat.add_le_add_right g _) 1) _
  have h : (L.map cost).sum ≤ L.length * U := by
    suffices ∀ S : List (Mat V), (∀ M ∈ S, cost M ≤ U) → (S.map cost).sum ≤ S.length * U from
      this L one
    intro S
    induction S with
    | nil => simp
    | cons M S ih =>
      intro g
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun u hu => g u (List.mem_cons_of_mem _ hu))) (g M (by simp))
  apply le_trans (Nat.add_le_add_left h _)
  dsimp only [trialWork,L,z]
  exact le_of_eq (by ring)

end GraphRegularity.Cost

namespace NotesBridge.LP
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Cost
variable {n b : ℕ}
def dataLength (n u : ℕ) := (4*n+3*n^2+5)*(2*n+n^2+1)*(2*u+4)+n

/-- Price the actual list of bounded LP instances rather than assuming
that every call costs the same. The external bound covers infeasibility. -/
theorem lp_cost {A : QMat n} {d : Fin n → ℕ} (ha : Input A b)
    (time : Program n → ℕ) (β : ℕ)
    (ext : ∀ M : Program n, M.bounded → ∀ u, M.fits u → time M ≤ GraphRegularity.Cost.price β (dataLength n u)) :
    ((requests d).map (fun g => time (program A d g))).sum ≤
      (W d)^2*n^2*GraphRegularity.Cost.price β (dataLength n (b+2*W d+1)) := by
  rw [← calls]
  suffices ∀ S : List (Guess n), (∀ g ∈ S, g ∈ requests d) →
      (S.map (fun g => time (program A d g))).sum ≤
        S.length*GraphRegularity.Cost.price β (dataLength n (b+2*W d+1)) from this _ (fun _ h => h)
  intro S
  induction S with
  | nil => simp
  | cons g S ih =>
    intro h
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
      (ext _ (bounded _ _ _) _ (fits ha (h g (by simp))))

end NotesBridge.LP

namespace GraphRegularity.Cost
open Algorithmic Algorithmic.Fast Algorithmic.Quad Algorithmic.Arithmetic Calibrated
variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {ε C : ℝ} {Q : Mat V → Cut V} {κ a s b : ℕ}

theorem bitsRat {x : ℝ} (h : Bits b x) : x ∈ R := by
  obtain ⟨r,e,_⟩ := reduced h
  exact RingHom.mem_fieldRange.mpr ⟨r,e⟩

/-- A single statement combining the direct approximation and cost guarantees
for the charged schedule, with an input-sensitive ordinary oracle. -/
theorem direct {e α β : ℕ} {cost : Mat V → ℕ} (oracle : PolynomialOracle cost β)
    (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (ha : ∀ p, Bits b (A p)) (hr : Bits e ε)
    (hn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (hu : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C) :
    let n := Fintype.card V
    let w := b + (e + (DPTime.scoreBits n b + 2) + 2*(4*κ+1))
    let T := price α (words n w κ)
    let U := price β (inputSize n w + n)
    let δ := tol κ ε (m A)
    let D := (scan A δ Q κ n).1
    Ratio.schemes A ε (ε*m A/2) (DPTime.evaluate A D).1 ∧
      metered A δ Q κ n T cost + T*DPTime.work D ≤
        DPTime.bound n (Fast.factor κ a) ⌈2/ε⌉₊ 0 (searchBudget n κ T U) (T*DPTime.slot n) := by
  intro n w T U δ D
  have g := DPTime.fast_total vec hk hq (fun p => bitsRat (ha p)) (bitsRat hr)
    hn hz hm he hu pa hc hs pr (searchBudget n κ T U) T
  have ha' (p) : Bits w (A p) := (ha p).mono (Nat.le_add_right _ _)
  have ht : Bits w δ := (DPTime.tol_bits (κ := κ) ha hr).mono (Nat.le_add_left _ _)
  unfold D
  rw [fastEq]
  exact ⟨g.1,(Nat.add_le_add_right (meter_le (κ := κ) (Q := Q) oracle ha' ht n T
    (Nat.le_self_pow (by decide) n)) _).trans g.2⟩

end GraphRegularity.Cost
