import Spanning.PoolTransfer
import Spanning.PoolMass
import Spanning.SolidLive

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] {s h k l e : ℕ}

theorem port_mass (sz : Fintype.card V = 2*h) (hp : 5 ≤ h)
    (odd : h = 2*l+1) (sq : s*s = 2*k+1) (kp : 0 < k) (a : PortPair V s) (coins : Finset I)
    (A : PortPair V s → I → World V s → Bool)
    (gap : ∀ b, a.1 ≠ b.1 → ∀ i ∈ coins,
      let S := law a b h true
      let T := law a b h false
      12*yes S (A b i)*T.card ≤ 12*yes T (A b i)*S.card + S.card*T.card)
    (plant : ∀ b, a.1 ≠ b.1 → ∀ w ∈ law a b h true,
      2*coins.card ≤ 3*(yes coins (fun i => A b i w)+e)) :
    coins.card*(ordinary V s).card ≤
      2*(∑ w ∈ ordinary V s, yes coins (fun i => A (reply a w) i w)) + 2*e*(ordinary V s).card := by
  let U := fresh {a.1} s
  let T := ordinary V s
  let score (w : World V s) := yes coins (fun i => A (reply a w) i w)
  have per (b : PortPair V s) (m : b ∈ U) :
      7*coins.card*(part T (reply a) b).card ≤
        12*(∑ w ∈ part T (reply a) b, score w) + 12*e*(part T (reply a) b).card := by
    have diff : a.1 ≠ b.1 := fun g => mem_fresh.mp m (mem_singleton.mpr g.symm)
    have live := law_live sz odd sq kp diff true
    have u := transfer _ _ coins (A b) live (gap b diff) (plant b diff)
    have eq : (∑ w ∈ part T (reply a) b, score w) =
        ∑ w ∈ part T (reply a) b, yes coins (fun i => A b i w) := by
      apply sum_congr rfl
      intro w z
      unfold score
      rw [show reply a w = b from (mem_filter.mp z).2]
    rw [eq]
    unfold T
    rwa [slice sz]
  have mass := sum_le_sum per
  have total := part_sum T (reply a) U (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at total
  simp only [sum_add_distrib,← mul_sum,part_sum,total] at mass
  exact trim T coins (fun w => reply a w ∈ U) score (nonloop sz hp a) mass

end Spanning.Lower.Exposure.Connected

