import OnlineReachabilityPreservers.MapleRates

/-! The packing alternatives hold in the same rectangle after any permitted deletions. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] {rows : I → List V}
variable {F : Finset (Finset (I × V))} {K q b t C m : ℕ}

def Pressure (F : Finset (Finset (I × V))) (K D q b C t : ℕ) : Prop :=
  (∃ P ⊆ F, Sparse P D (q+1) C ∧ t*K < P.card) ∧
  ∀ f g, Nominated F f g q b → ∃ P ⊆ F, (∀ v, (Larch.star P v).card ≤ D) ∧
    Separate P f g ∧ t*K < P.card

theorem pressure (width : ∀ e ∈ F, q < e.card ∧ e.card ≤ m)
    (room : m.choose (q+1)*(q+1) ≤ b*C) (pc : 0 < C) (up : m ≤ b)
    (rich : Rich F K q (t*b)) : Pressure F K (96*(t*b)) q b C t := by
  have cancel {P : Finset (Finset (I × V))} (h : t*b*K < P.card*b) : t*K < P.card := by
    rw [mul_right_comm] at h
    exact lt_of_mul_lt_mul_right' h
  constructor
  · obtain ⟨P,sub,good,large⟩ := rich _ _ _ (slice_rules width up room pc)
    exact ⟨P,sub,sparse_iff.mp good,cancel large⟩
  intro f g pick
  obtain ⟨P,sub,good,large⟩ := rich _ _ _ (pair_rules (fun e h => (width e h).2.trans up) pick)
  exact ⟨P,sub,good.1,unique.mpr good.2,cancel large⟩

theorem at_six {U : Finset (I × V)} (safe : localOrderAdmissible true 5 rows)
    (h : Rich (supports rows true 6 U) K 8 20) :
    Pressure (supports rows true 6 U) K 1920 8 20 99 1 := by
  refine pressure (m := 12) (b := 20) (t := 1) (q := 8) (C := 99) ?_ (by decide) (by decide) (by decide) h
  intro e he
  have := Birch.lengths he safe
  omega

theorem at_eight {U : Finset (I × V)} (safe : localOrderAdmissible false 6 rows)
    (h : Rich (supports rows false 8 U) K 12 120) :
    Pressure (supports rows false 8 U) K 11520 12 30 243 4 := by
  refine pressure (m := 16) (b := 30) (t := 4) (q := 12) (C := 243) ?_ (by decide) (by decide) (by decide) h
  intro e he
  have := Birch.lengths he safe
  omega

end OnlineReachabilityPreservers.Maple
