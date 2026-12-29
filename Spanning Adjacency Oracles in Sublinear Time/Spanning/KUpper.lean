import Spanning.KProb
import Spanning.KCap

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

theorem charged_bound (hn : 2 ≤ n) (kp : 1 ≤ k) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    ((k*cap n L R (L*99) k+4:ℕ):K) ≤ 40000000000*n*(k:K)^3*(L:K)^6/ε := by
  intro L R
  have h := limits_for hn ep
  obtain ⟨p,q⟩ := resolution_range hn ep es
  have r : (R:K)*ε ≤ 2*L := (mul_le_mul_of_nonneg_left
    (show ε ≤ resolution ε n from le_max_left ..) (Nat.cast_nonneg _)).trans
      (factor_bound p q h.basic.1)
  rw [le_div_iff₀ ep]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap_bound h kp)) ep.le).trans
  change ((20000000000*n*k^3*R*L^5:ℕ):K)*ε ≤ _
  push_cast
  calc
    _ = 20000000000*n*(k:K)^3*(L:K)^5*((R:K)*ε) := by ring
    _ ≤ 20000000000*n*(k:K)^3*(L:K)^5*(2*L) :=
      mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

theorem polylog (c b : ℕ) : Adjacency.Polylog reader
    (fun n ds => ds.length ≤ c*(Nat.clog 2 n+1)^b ∧ ∀ d ∈ ds, RAM.Readable d) := by
  refine ⟨13*c+3,b+1,fun n ds ok u v => ?_⟩
  let L := Nat.clog 2 n
  have t : ds.length*(10*L+13)+3 ≤ (13*c+3)*(L+1)^(b+1) := by
    have z := Nat.one_le_pow (b+1) (L+1) (by omega)
    calc
      _ ≤ c*(L+1)^b*(13*(L+1)) + 3*(L+1)^(b+1) :=
        Nat.add_le_add (Nat.mul_le_mul ok.1 (by omega)) (Nat.le_mul_of_pos_right _ z)
      _ = _ := by ring
  constructor
  · change (ask u v ds).steps ≤ _
    rw [ask_cost]
    exact (Nat.add_le_add_left (by decide : 1 ≤ 3) _).trans t
  · intro adj
    rw [read_limit]
    exact t

open Classical in
/-- The bounded accuracy regime of Theorem 2.7. The explicit dependence
on k remains visible even for non-polylogarithmic k. -/
theorem bounded_upper (I : Input n) (hn : 2 ≤ n) (kp : 1 ≤ k) (ks : k ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    let p := construct I (Random.Port.canonical hn) L R (L*99) k 0 []
    let budget := k*cap n L R (L*99) k + 4
    FitsTime L (List (RAM.Local n)) p budget ∧
    (budget:K) ≤ 40000000000*n*(k:K)^3*(L:K)^6/ε ∧
    p.loss (fun ds => ¬Good I ε k ds) ≤ 1/(n:ℚ)^81 := by
  intro L R p budget
  exact ⟨series_time (limits_for hn ep) Linked.nil I _ R (L*99) k 0 k (by omega) rfl,
    charged_bound hn kp ep es,finite_loss I _ hn ks ep es⟩

end Spanning.CertRead
