import Spanning.ScalePoly
import Spanning.KUpper

namespace Spanning.CertRead
open Scales Memory Sampling Sampling.Machine Memory.Bounds State
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

def multiplier (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  40000000000*(k n)^3*(Nat.clog 2 n)^6

theorem multiplier_poly {k : ℕ → ℕ} (h : Poly k) : Poly (multiplier k) :=
  ((constant 40000000000).mul (h.power 3)).mul (logarithm.power 6)

open Classical in
theorem family {k : ℕ → ℕ} (h : Poly k) (positive : ∀ n, 1 ≤ k n) :
    ∃ N c d : ℕ, ∀ n ≥ N, ∃ hn : 2 ≤ n, ∀ (I : Input n) (ε : K), 0 < ε → ε < 1 →
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let p := construct I (Random.Port.canonical hn) L R (L*99) (k n) 0 []
    let budget := k n*cap n L R (L*99) (k n)+4
    FitsTime L (List (RAM.Local n)) p budget ∧
    (budget:K) ≤ n*((c:K)*((L:K)+1)^d)/ε ∧
    p.loss (fun ds => ¬(Good I ε (k n) ds ∧ Adjacency.Fast (reader n) ds c d)) ≤
      1/(n:ℚ)^81 := by
  obtain ⟨N,hN⟩ := h.eventual
  obtain ⟨a,b,M,s⟩ := h
  obtain ⟨e,j,G,t⟩ := multiplier_poly (k := k) ⟨a,b,M,s⟩
  obtain ⟨x,y,f⟩ := polylog a b
  refine ⟨N+M+G,e+x,j+y,fun n hn => ⟨(hN n (by omega)).1,?_⟩⟩
  intro I ε ep es L R p budget
  obtain ⟨time,cost,loss⟩ := bounded_upper I (hN n (by omega)).1 (positive n)
    (hN n (by omega)).2 ep es
  refine ⟨time,cost.trans ?_,?_⟩
  · have v : multiplier k n ≤ (e+x)*(L+1)^(j+y) :=
      (t n (by omega)).trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    apply div_le_div_of_nonneg_right _ ep.le
    calc
      _ = n*(multiplier k n:K) := by unfold multiplier; push_cast; ring
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left n v
  · have le : Adjacency.time n x y ≤ Adjacency.time n (e+x) (j+y) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    have ext : ∀ ds, Good I ε (k n) ds → Adjacency.Fast (reader n) ds (e+x) (j+y) := by
      intro ds ok u v
      have z := f n ds ⟨ok.1.le.trans (s n (by omega)),ok.2.1⟩ u v
      exact ⟨z.1.trans le,fun adj => (z.2 adj).trans le⟩
    simp only [and_iff_left_of_imp (ext _)]
    exact loss

end Spanning.CertRead
