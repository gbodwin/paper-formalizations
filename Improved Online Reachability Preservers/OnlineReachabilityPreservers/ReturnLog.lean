import OnlineReachabilityPreservers.ReturnConcentration

/-! A logarithmic loss in the fourth-power ratio, at the input cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h M C : ℕ}

theorem log_output (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (positive : 0 < ∑ i, (rows i).length) (pos : 0 < C)
    (scale : 40960000*(h-1)*n^3*p^2 ≤ C^2*(∑ i, (rows i).length)^4) :
    RowBand.Clean n p (h+4) (∑ i, (rows i).length) (logLoss h C) := by
  let M := ∑ i, (rows i).length
  have costly := logLoss_large h C
  by_cases dense : 44*(h+6)*max n p ≤ M
  · by_cases spread : IncidenceSpread rows C
    · obtain ⟨v,hv,q,hq,out,nd,ok,keep,cap,caps⟩ :=
        regularization_of_spread (half:=true) (k:=h+4) ss free positive spread
      exact ⟨v,hv,q,hq,out,nd,ok,keep.trans (Nat.mul_le_mul_right _ (le_max_right ..)),cap,caps⟩
    obtain ⟨v,hv,q,hq,out,nd,ok,keep,cap,caps⟩ :=
      concentrated rows ss free large dense scale pos spread
    exact ⟨v,hv,q,hq,out,nd,ok,keep.trans (Nat.mul_le_mul_right _ costly),cap,caps⟩
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  have bound := (le_of_not_ge dense).trans (Nat.mul_le_mul_right _
    (show 44*(h+6) ≤ logLoss h C from le_max_left ..))
  obtain ⟨v,hv,q,hq,out,nd,freeOut,keep,cap,caps⟩ :=
    Cascade.linear (k:=h+4) hn hp positive (by omega : 0 < logLoss h C) bound
  exact ⟨v,hv,q,hq,out,nd,freeOut.halfFree,keep,cap,caps⟩

def factor (n p M h : ℕ) :=
  Nat.sqrt (40960000*(h-1)*n^3*p^2 / M^4) + 1

theorem factor_le (n p h : ℕ) (pos : 0 < M) :
    40960000*(h-1)*n^3*p^2 ≤ (factor n p M h)^2*M^4 := by
  let a := 40960000*(h-1)*n^3*p^2
  have b : a/M^4 < (factor n p M h)^2 := by
    simpa only [factor,a,pow_two] using Nat.lt_succ_sqrt (a/M^4)
  exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < M^4)).mp b).le

theorem fourth_output (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    RowBand.Clean n p (h+4) M (logLoss h (factor n p M h)) :=
  log_output rows ss free large positive (Nat.succ_pos _) (factor_le n p h positive)

end OnlineReachabilityPreservers.Detour.Interior
