import Spanning.WordFrame

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random CPU Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

theorem limits_for (hn : 2 ≤ n) (ep : 0 < ε) :
    let L := Nat.clog 2 n
    Limits n L (State.factor (resolution ε n) L) := by
  intro L
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  exact ⟨hn,rfl,Nat.ceil_pos.mpr (div_pos (by exact_mod_cast lp)
    (ep.trans_le (le_max_left ..))),counter_limit ep n L⟩

open Classical in
theorem frame_oracle (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    Space n L ∧ Fits L (bits n L R) ∧
    (∀ (a : Live (Vertex n)) H b f, Safe a H b L f → Frame a H b L R f) ∧
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ (I : Input n) (trap : Meter n (Result n)),
      (∀ t, guardedRun hn L R trap t I = preprocess hn L R t I) ∧
      (univ.filter fun t => ¬Meter.success I ε (allowance n L R)
        (guardedRun hn L R trap t I)).card * n^95 ≤ Fintype.card (Port.Tape n L R) := by
  intro L R
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,price,all⟩ := scalar_oracle hn ep es
  refine ⟨space h,(tape_cap h).2.2,fun _ _ _ _ ok => frame_ok h ok,price,?_⟩
  intro I trap
  refine ⟨fun t => guardedRun_eq hn h trap t I,?_⟩
  simp only [guardedRun_eq hn h]
  exact (all I).2

end Spanning.Memory.Bounds
