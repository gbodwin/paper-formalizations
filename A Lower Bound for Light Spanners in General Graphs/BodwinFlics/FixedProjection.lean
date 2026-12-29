import BodwinFlics.CycleProjection
import BodwinFlics.CycleCount

/-! §2.4. In the fixed-k regime take s = ε⁻¹ > 2k.
Every candidate meets the c = 0 constraint. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}

noncomputable def threshold (k s : ℕ) : ℝ := (1+(s:ℝ)⁻¹)*(2*(k:ℝ))

theorem threshold_mul (k : ℕ) (hs : 0 < s) :
    threshold k s * s = ((2*k+2*k*s : ℕ):ℝ) := by
  have hn : (s:ℝ) ≠ 0 := by positivity
  unfold threshold
  push_cast
  field_simp
  ring

theorem threshold_spacer (hk : 2 ≤ k) (hs : 2*k < s) :
    threshold k s * s ≤ 3*↑(k*s) := by
  rw [threshold_mul k (by omega)]
  have hb : 2*k+2*k*s ≤ 3*(k*s) := by
    have hh := Nat.mul_le_mul_left k (show 2 ≤ s by omega)
    nlinarith
  exact_mod_cast hb

set_option maxHeartbeats 500000 in
theorem fixed_projection (hk : 2 ≤ k) (hs : 2*k < s) (hg : HighGirth F (2*k-1))
    (h : 4*(k*s)*n ≤ N) (ω : Fin n × Fin n → Fin (k*s)) (e : F.Adj u v)
    (he : Threatened (chordsOf h ω F) s (threshold k s) (liftEdge h ω s(u,v))) :
    ∃ q ∈ cyclesThrough e (2*k), steps ω q u v ≤ 2*k := by
  obtain ⟨a,p,hp,he,hcost⟩ := he
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨q,hq,_,hstep⟩ := project_cycle h ω hs' e p hp he
    (hcost.trans (threshold_spacer hk hs))
  have hw := hstep.trans hcost
  rw [threshold_mul k (by omega)] at hw
  have hnat : steps ω q u v + (Walk.cons e q).length*s ≤ 2*k+2*k*s := by
    exact_mod_cast hw
  have hlow := circuit_lower hg hq
  have hlen : (Walk.cons e q).length = 2*k := by
    by_contra hn
    have hh := Nat.mul_le_mul_right s (show 2*k+1 ≤ (Walk.cons e q).length by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hsimple := circuit_minimal hg hq (by omega)
  rw [hlen] at hnat
  rw [Walk.length_cons] at hlen
  exact ⟨q,mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr (by omega),hsimple⟩,by omega⟩

end BodwinFlics
