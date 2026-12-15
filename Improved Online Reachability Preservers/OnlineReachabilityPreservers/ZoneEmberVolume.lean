import OnlineReachabilityPreservers.ZoneEmberSelect

/-! Absolute fourth-power threshold for the block split, allowing the initial family to use up to twice the number of vertices. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
structure Region (n p M : ℕ) : Prop where
  tall : 2^17*n ≤ M
  wide : 2^20*p ≤ M
  volume : 2^65*n^2*p^3 ≤ M^4

variable {B a : ℕ}

theorem Region.fourth (r : Region n p M) (hn : 0 < n) (hp : 0 < p)
    (num : B*(M/(2^17*n))*(M/(2^20*p))*(M/(2^17*n)) ≤ p^2) : 256*B ≤ M := by
  let D := M/(2^17*n)
  let L := M/(2^20*p)
  have d : M ≤ 2*(2^17*n)*D := Fork.twice (by positivity) r.tall
  have e : M ≤ 2*(2^20*p)*L := Fork.twice (by positivity) r.wide
  have pos : 0 < M := lt_of_lt_of_le (by positivity) r.tall
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M*M*M by positivity)
  calc
    _ ≤ 256*B*((2*(2^17*n)*D)*(2*(2^20*p)*L)*(2*(2^17*n)*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul d e) d)
    _ = 2^65*n^2*p*(B*D*L*D) := by ring
    _ ≤ 2^65*n^2*p*p^2 := Nat.mul_le_mul_left _ num
    _ = 2^65*n^2*p^3 := by ring
    _ ≤ M^4 := r.volume
    _ = _ := by ring

theorem Region.narrow (few : p^3 ≤ n^2) (tall : 2^20*n ≤ M) : Region n p M := by
  have pn : p ≤ n := by
    by_cases hp : 0 < p
    · exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans few)
    omega
  refine ⟨by omega,(Nat.mul_le_mul_left _ pn).trans tall,?_⟩
  calc
    _ ≤ 2^65*n^2*n^2 := Nat.mul_le_mul_left _ few
    _ = 2^65*n^4 := by ring
    _ ≤ (2^20*n)^4 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ M^4 := Nat.pow_le_pow_left tall _

theorem thin {src : Fin p → List (Fin a)}
    (ss : ∀ i, (src i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before src) (h+4))
    (r : Region n p M) (hn : 0 < n) (hp : 0 < p) (few : a ≤ 2*n)
    (pw : 0 < W) (room : (∑ i, (src i).length) ≤ p*W) :
    ∃ out : Fin p → List (Fin a), (∀ i, (out i).Sublist (src i)) ∧
      76*(∑ i, (src i).length) + 80*(∑ i, (AllCrossings.starts out W h i).length) ≤
        80*(∑ i, (out i).length) + M := by
  let D := M/(2^17*n)
  let L := M/(2^20*p)
  have d : 2^17*(n*D) ≤ M := by rw [← mul_assoc];exact Nat.mul_div_le ..
  have l : 2^20*(p*L) ≤ M := by rw [← mul_assoc];exact Nat.mul_div_le ..
  have pos : 0 < L := Nat.div_pos r.wide (by positivity)
  obtain ⟨out,sub,num,pay⟩ := select ss large free D pos pw room
  have b := r.fourth hn hp num
  have tall := r.tall
  have extra : a*(2*D+1) ≤ 4*(n*D)+2*n :=
    (Nat.mul_le_mul_right _ few).trans_eq (by ring)
  exact ⟨out,sub,by omega⟩

end OnlineReachabilityPreservers.Detour.Ember
