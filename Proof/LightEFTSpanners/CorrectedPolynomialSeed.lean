import LightEFTSpanners.CorrectedSeedMachine

/-! The executable seed has a common polynomial bound on the
non-saturated branch. The algorithm uses the actual input bit lengths. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Raw Raw.Binary SeedBudget StrictLP StrictLP.Meter

private theorem n_poly : BoundedByPoly Size.total Size.n :=
  .base (fun x => by unfold Size.total; omega)
private theorem m_poly : BoundedByPoly Size.total Size.m :=
  .base (fun x => by unfold Size.total; omega)
private theorem b_poly : BoundedByPoly Size.total Size.b :=
  .base (fun x => by unfold Size.total; omega)

set_option maxHeartbeats 3000000

private theorem cut_poly : BoundedByPoly Size.total (fun x => dim x.n) := by
  unfold dim
  with_reducible
    repeat'
      first
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem constraints_poly : BoundedByPoly Size.total (fun x => count x.n) := by
  unfold count
  with_reducible
    repeat'
      first
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem digits_poly : BoundedByPoly Size.total (fun x => digitsBound x.m x.b) := by
  unfold digitsBound
  with_reducible
    repeat'
      first
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem start_poly : BoundedByPoly Size.total (fun x => initial x.n x.m x.b) := by
  unfold initial coeff Flow.allowance
  with_reducible
    repeat'
      first
      | exact digits_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem depth_poly : BoundedByPoly Size.total (fun x => fuel x.n x.m x.b) := by
  unfold fuel limit
  with_reducible
    repeat'
      first
      | exact cut_poly
      | exact start_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem height_poly : BoundedByPoly Size.total (fun x => heightBits x.n x.m x.b) := by
  unfold heightBits multiplier
  with_reducible
    repeat'
      first
      | exact cut_poly
      | exact depth_poly
      | exact start_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem register_poly : BoundedByPoly Size.total (fun x => registers (dim x.n) (count x.n) (heightBits x.n x.m x.b)) := by
  unfold registers baseBits
  with_reducible
    repeat'
      first
      | exact cut_poly
      | exact constraints_poly
      | exact height_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem flow_poly : BoundedByPoly Size.total (fun x => allFlows x.n x.m) := by
  unfold allFlows Pack.Meter.querySlots Pack.Meter.networkSlots Pack.Meter.stageSlots Pack.Meter.searchSlots Pack.Meter.pushSlots
  with_reducible
    repeat'
      first
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem test_poly : BoundedByPoly Size.total (fun x => testSlots (dim x.n) (count x.n) (dim x.n) (fuel x.n x.m x.b)) := by
  unfold testSlots initSlots StrictLP.Meter.loopSlots passSlots changeSlots stepSlots StrictLP.Meter.prepare trailSlots StrictLP.Meter.scan StrictLP.Meter.direct
  dsimp only
  with_reducible
    repeat'
      first
      | exact cut_poly
      | exact constraints_poly
      | exact depth_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem probe_poly : BoundedByPoly Size.total (fun x => probeSlots x.n x.m x.b) := by
  unfold probeSlots build
  with_reducible
    repeat'
      first
      | exact test_poly
      | exact cut_poly
      | exact constraints_poly
      | exact flow_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem time_poly : BoundedByPoly Size.total (fun x => total x.n x.m x.b) := by
  unfold total records searchSlots trialSlots buySlots inspectSlots
  with_reducible
    repeat'
      first
      | exact digits_poly
      | exact probe_poly
      | exact flow_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

private theorem store_poly : BoundedByPoly Size.total (fun x => arena x.n x.m x.b) := by
  unfold arena
  with_reducible
    repeat'
      first
      | exact time_poly
      | exact cut_poly
      | exact constraints_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul

private theorem word_poly : BoundedByPoly Size.total (fun x => word x.n x.m x.b) := by
  unfold word
  with_reducible
    repeat'
      first
      | exact store_poly
      | exact start_poly
      | exact register_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow
      | apply BoundedByPoly.log2

private theorem total_poly : BoundedByPoly Size.total (fun x => budget x.n x.m x.b) := by
  unfold budget price heavy move
  with_reducible
    repeat'
      first
      | exact time_poly
      | exact word_poly
      | exact store_poly
      | exact n_poly
      | exact m_poly
      | exact b_poly
      | apply BoundedByPoly.const
      | apply BoundedByPoly.add
      | apply BoundedByPoly.mul
      | apply BoundedByPoly.pow

theorem polynomial_seed : PolynomialSeed machine := by
  obtain ⟨p,hp⟩ := total_poly
  refine ⟨quota,p,machine_correct,?_⟩
  intro n xs q f k s eps eta _
  let B := inputBits xs f k eps eta
  have hb : rowBits xs ≤ B := le_max_left _ _
  let t : Size := ⟨n,xs.length,rowBits xs,s+(B-rowBits xs)⟩
  have ht : size xs f k s eps eta = Size.total t := by
    change n+xs.length+B+s+1 = n+xs.length+rowBits xs+(s+(B-rowBits xs))+1
    omega
  rw [ht]
  exact hp t

end LightEFTSpanners.SeedMatrix.Meter
