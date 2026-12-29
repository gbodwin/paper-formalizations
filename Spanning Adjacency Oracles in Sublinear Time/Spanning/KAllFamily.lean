import Spanning.KAll
import Spanning.ScaleCert

namespace Spanning.CertRead
open Memory Memory.Bounds Sampling Sampling.Machine State Finset Scales
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

def queryBound (k : ℕ → ℕ) (n : ℕ) := k n*(10*Nat.clog 2 n+13)+3

theorem query_growth {k : ℕ → ℕ} (h : Poly k) : Poly (queryBound k) :=
  (h.mul (((constant 10).mul logarithm).add (constant 13))).add (constant 3)

open Classical in
theorem all_family {k : ℕ → ℕ} (h : Poly k) (positive : ∀ n, 1 ≤ k n) :
    Poly (multiplier k) ∧ Poly (queryBound k) ∧
    ∃ N, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ (ε : K), 0 < ε → ε < 1 →
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let t := k n*cap n L R (L*99) (k n) + 4
    let T := BlockTape L (t/coinCost L)
    Fintype.card T = 2^chargeBits L t ∧ chargeBits L t ≤ t ∧
    (t:K) ≤ n*(multiplier k n:K)/ε ∧
    ∀ I : Input n,
      (∀ z : T, (prepare I hn R (k n) z).steps ≤ t+2 ∧
        always I (k n) (prepare I hn R (k n) z).val) ∧
      n^81*(univ.filter fun z : T =>
        ¬Good I ε (k n) (prepare I hn R (k n) z).val).card ≤ Fintype.card T := by
  obtain ⟨N,hN⟩ := h.eventual
  refine ⟨multiplier_poly h,query_growth h,N,fun n nn => ⟨(hN n nn).1,?_⟩⟩
  intro ε ep es L R t T
  obtain ⟨a,b,p,u⟩ := every_tape n (hN n nn).1 (positive n) (hN n nn).2 ep es
  refine ⟨a,b,p.trans_eq ?_,u⟩
  unfold multiplier
  push_cast
  ring

end Spanning.CertRead
