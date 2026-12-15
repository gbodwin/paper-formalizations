import OnlineReachabilityPreservers.ZoneBerylProduct

/-! The volume and density thresholds are absolute constants, independent of the exclusion cutoff. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {M B : ℕ}

theorem fourth (hn : 0 < n) (hp : 0 < p) (tall : 1024*n ≤ M) (long : 8*p ≤ M)
    (vol : 2^24*n^3*p^2 ≤ M^4)
    (num : B*(M/(128*n))*(M/(8*p))*(M/(128*n)) ≤ n*p) : 32*B ≤ M := by
  let D := M/(128*n)
  let L := M/(8*p)
  have d : M ≤ 144*n*D := by
    have k : 8 ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < 128*n)).mpr (by omega)
    have pay := Nat.mul_le_mul_left (16*n) k
    have raw : M < 128*n*(D+1) := Nat.lt_mul_div_succ _ (by omega)
    rw [show 144*n*D = 128*n*D + 16*n*D by ring]
    rw [mul_add,mul_one] at raw
    omega
  have e : M ≤ 2*(8*p)*L := Fork.twice (by omega) long
  have pos : 0 < M := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M*M*M by positivity)
  calc
    _ ≤ 32*B*((144*n*D)*(2*(8*p)*L)*(144*n*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul d e) d)
    _ = 10616832*n^2*p*(B*D*L*D) := by ring
    _ ≤ 10616832*n^2*p*(n*p) := Nat.mul_le_mul_left _ num
    _ = 10616832*n^3*p^2 := by ring
    _ ≤ 2^24*n^3*p^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ M^4 := vol
    _ = _ := by ring

theorem core_exists (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (hn : 0 < n) (hp : 0 < p)
    (tall : 1024*n ≤ ∑ i, (rows i).length) (long : 8*p ≤ ∑ i, (rows i).length)
    (vol : 2^24*n^3*p^2 ≤ (∑ i, (rows i).length)^4) :
    ∃ core, Core rows core h ∧ 4*(∑ i, (rows i).length) ≤ 7*∑ i, (core i).length := by
  let K := ∑ i, (rows i).length
  let D := K/(128*n)
  let L := K/(8*p)
  obtain ⟨out,loss,c,num,bill⟩ := reduce ss large free D L
  have bound := fourth hn hp tall long vol num
  have d : 128*(n*D) ≤ K := by rw [← mul_assoc];exact Nat.mul_div_le ..
  have l : 8*(p*L) ≤ K := by rw [← mul_assoc];exact Nat.mul_div_le ..
  rw [show n*(D+1) = n*D+n by ring,show n*(2*(D+1)+1) = 2*(n*D)+3*n by ring] at bill
  exact ⟨out,c,by unfold K at d l; omega⟩

end OnlineReachabilityPreservers.Detour.Beryl
