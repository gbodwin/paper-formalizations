import Terminal
import Bridge
import GreedyShortcuts.RawGeneralGreedy

namespace ShortcutRAM

/-- Unconditional I/O and work from raw records. The intermediate graph
in H is represented by the actual selection bits after the final pass. -/
theorem io_and_work (c : Config) (hn : 8 ≤ c.n)
    (ok : ∀ p ∈ c.input, p.1 < c.n ∧ p.2 < c.n) :
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    Encodes c (states c (passes c)).1 (run c.n c.input).1 ∧
    (∀ k u v, u < c.n → v < c.n →
      (rd (states c k).1 1 (u*c.n+v) = 1 ↔ present c c.input.size u v)) ∧
    (∀ k < passes c, ready c k → SafeRows c k →
      (live c (snapshot c k) → ∃ u v, RecordsChoice c k u v) ∧
      (¬live c (snapshot c k) → ∀ t, k < t → ∀ j,
        rd (states c t).1 13 j = rd (states c k).1 13 j)) := by
  refine ⟨whole_program _ _ hn,?_,?_,fun k _ => one_round (space c) k⟩
  · exact (final_output (space c)).symm ▸ serialize_correct (space c) _
  intro k u v hu hv
  rw [frozen _ _ _ _ (Or.inl rfl),initial_records]
  exact loaded (space c) ok hu hv _ le_rfl

end ShortcutRAM

namespace GreedyShortcuts.KernelSamplingBalance
/-- In the small-target regime the literal raw driver cannot enter
the sampled branch. This removes the fourth power in that regime. -/
theorem small_target {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (hs : B^3 ≤ n) :
    logarithm n * n < (parameter n B)^3 := by
  let L := logarithm n
  have hl : 0 < L := by unfold L logarithm; omega
  have h := cube_allowance _ _ _ (parameter_target n B hB)
  by_contra! e
  have upper := Nat.mul_le_mul hs (Nat.pow_le_pow_left e 2)
  have hh : (42*L)^3*n^3 ≤ n*(L*n)^2 := h.trans upper
  have strict : L^2 < (42*L)^3 := calc
    _ ≤ L^3 := Nat.pow_le_pow_right hl (by decide)
    _ < _ := Nat.pow_lt_pow_left (by omega) (by decide)
  have fail := Nat.mul_lt_mul_of_pos_right strict (by positivity : 0 < n^3)
  exact (not_lt_of_ge hh) (by convert fail using 1; ring)

theorem small_card {n : ℕ} (edge : Fin n → Fin n → Bool) (B : ℕ)
    (hB : 5 ≤ B) (hs : B^3 ≤ n) :
    (RawGeneralGreedy.output edge B).card ≤
      45408000*(Nat.log 2 (n^3)+1)*(n+n^2/B^3+1) := by
  have hn : B < n := by nlinarith [Nat.pow_le_pow_left hB 2]
  have hlarge := small_target (by omega : 0<n) (by omega : 0<B) hs
  have hk : ¬(parameter n B)^3 ≤ logarithm n*n := by omega
  unfold RawGeneralGreedy.output
  simp only [ite_eq_right (not_le.mpr hn),ite_eq_left hB,ite_eq_right hk]
  exact SCCGeneral.retarget_card n B _ hB (RawSCCGreedy.output_card_any edge _ (by omega))
end GreedyShortcuts.KernelSamplingBalance
