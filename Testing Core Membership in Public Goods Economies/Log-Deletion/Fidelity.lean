import PublicGoods
set_option autoImplicit false
open Set PublicGoods PublicGoods.Scale

namespace PublicGoods.Checked
/-- Exact reference-based primal access. The core predicate is expanded here. -/
theorem core_test {n : ℕ} [NeZero n] (O : Oracle) (E : Economy (Fin n))
    (a : Vec (Fin n)) (ha : a ∈ Box) :
    let r := run O E ha
    (r.answer = true ↔
      ¬ ∃ (C : Set (Fin n)) (b : Vec (Fin n)), C.Nonempty ∧ b ∈ Icc 0 1 ∧
        (∀ i, i ∉ C → b i = 0) ∧ ∀ i ∈ C, E.u a i < E.u b i) ∧
    calls r.ops ≤ 7*n+2 ∧ r.ops.length ≤ 14*n+6 ∧
    (∀ (B : ℕ) (c : ℕ → Op → ℕ), (∀ k op, c k op ≤ B) →
      scalarCost c 0 r.ops ≤ B*(14*n+6)) := by
  let r := run O E ha
  refine ⟨r.correct.trans ?_,by simpa using r.queries,by simpa using r.bound,
    fun _ c h => (theorem17 O E ha c h).2.2.2⟩
  constructor
  · rintro h ⟨C,b,hb⟩
    exact h C b hb
  exact fun h C b hb => h ⟨C,b,hb⟩

theorem all_ties {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι)
    (x c t z : Vec ι) (hc : c ∈ Box) (ht : E.u c ≤ t) (ho : E.Opt c t x)
    (hn : E.gain t x ≤ 0) (hp : ∀ i, 0 < x i)
    (r : Rows ι) (hm : Batch E x r) (m : ℝ) (hmin : Minimum (charges E x r) m)
    (hz : Best E x (m/2) z) :
    ∀ k, (∀ i, z i ≤ z k) → ∀ b ∈ Icc 0 c,
      (∀ i, 0 < b i → t i < E.u b i) → b k = 0 :=
  fun k hk _ hb hg => calibrated hc ht ho hn hp hm hmin hz k hk ⟨hb,hg⟩
end PublicGoods.Checked
