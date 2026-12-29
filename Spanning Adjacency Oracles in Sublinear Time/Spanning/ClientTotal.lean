import Spanning.ClientBindings
import Spanning.TotalReal

namespace Spanning.Total
open Random Scales Finset

open Classical in
theorem adaptive_upper :
    Poly softRate ∧ ∃ c k : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 →
      let L := Nat.clog 2 n
      ∃ R ≤ L*(n+1), ∃ b : ℕ, (b:ℝ) ≤ (softRate n:ℝ)*n/ε ∧
        Fintype.card (Port.Tape n L R) = 2^b ∧ ∀ I : Input n,
        (∀ z : Port.Tape n L R,
          let t := build R z I
          let H := graph I t.val
          Safe I t ∧ (t.steps:ℝ) ≤ (softRate n:ℝ)*n/ε ∧
          Adaptive.Works I H
            (Adaptive.pair ((reader n).ordinary t.val I.adj) ((reader n).promised t.val))
            (Adjacency.time n c k)) ∧
        (univ.filter fun z : Port.Tape n L R =>
          let H := graph I (build R z I).val
          ¬(Spans I.graph H ∧ (H.card:ℝ) ≤ (1+ε)*n)).card*n^95 ≤ 2^b := by
  obtain ⟨rate,⟨c,k,time⟩,h⟩ := real_upper
  refine ⟨rate,c,k,?_⟩
  intro n hn ε ep es L
  obtain ⟨R,word,b,budget,card,a⟩ := h n hn ε ep es
  refine ⟨R,word,b,budget,card,fun I => ⟨?_,?_⟩⟩
  · intro z t H
    obtain ⟨safe,steps⟩ := (a I).1 z
    exact ⟨safe,steps,Adaptive.reader safe.2.2 (time n t.val trivial)⟩
  · apply le_trans _ (a I).2
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro z hz
    exact mem_filter.mpr (mem_filter.mp hz)

end Spanning.Total
