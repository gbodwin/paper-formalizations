import AdaptiveClean
namespace GraphRegularity.Gate.Blocks
open Addr
theorem durationMono (n b U : ℕ) {j k : ℕ} (h : j ≤ k) :
    Strong.duration n j b U ≤ Strong.duration n k b U := by
  unfold Strong.duration Stream.duration Blocks.time Blocks.per Inner.time Sum.time
    Sum.cost Sum.price sumTime eachTime loopTime addCost readTime readCost Copy.time
  dsimp only
  gcongr

theorem drainMono (n w : ℕ) {j k : ℕ} (h : j ≤ k) :
    Drain.time n w j ≤ Drain.time n w k := by
  unfold Drain.time
  gcongr
end GraphRegularity.Gate.Blocks
