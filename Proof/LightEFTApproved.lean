import CorrectedLightEFTSpanners
import TreeBallot
import ApprovedTen
import Sampler13
import LiteralSchedule
import HostCharge
import Multiplicity
import Endpoint
import ClippedJob
import RealParameters
import ElasticLower
import StretchObstruction
import GreedyEndpoints
import Conditional
import IdealVotes
import VertexLower
import ParallelBound
import RealTransfer

/-! Sampling conventions for Algorithms 2 and 3.
The inclusion rule uses the original f in the quota and only floors the
sampling denominator at two. The trial count uses the dense ID capacity m.
For compact simple inputs the original logarithmic order follows below. -/
namespace LightEFTSpanners.NativeWeighted.Layers
open Raw.Binary

theorem approved_sampler (n m f q s : ℕ) :
    Sampler.rate f = 1/((max 2 f : ℕ):ℝ) ∧
    (f = 1 → Sampler.rate f = 1/2) ∧
    (2 ≤ f → Sampler.rate f = 1/(f:ℝ)) ∧
    Sampler.quota q f = q+1-2*f ∧
    Sampler.reps (Sampler.size n m) s = 128*(s+6)*digits (n+m+2) ∧
    (2 ≤ n → m ≤ n^2 → Sampler.reps (Sampler.size n m) s ≤ 3*Sampler.reps n s) := by
  refine ⟨rfl,?_,?_,rfl,rfl,fun hn hm => Exact.simple_count hn hm s⟩
  · rintro rfl
    exact (Exact.one_fault n s m q 1 m).1
  · intro hf
    simp only [Sampler.rate,Sampler.divisor,max_eq_right hf]

end LightEFTSpanners.NativeWeighted.Layers
