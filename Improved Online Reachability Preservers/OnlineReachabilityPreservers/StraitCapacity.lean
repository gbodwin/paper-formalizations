import OnlineReachabilityPreservers.StraitBundle

/-! Between sets of a tenth of the total mass, construct disjoint step
supports with a loss of order the fourth power of the logarithm. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k C B r : ℕ} {rows : Family n p} {S T : Finset (Fin p × Fin n)}
  {X : Finset (Fin n)} {I : Finset (Fin p)}

def routeBudget (M : ℕ) := 20*(2*divisor M+1)*(16*divisor M)

theorem charge_small (budget : r * routeBudget M ≤ min n p)
    (cap : X.card + I.card ≤ r*(16*divisor M)) : 20*charge M X I ≤ M := by
  let b := min n p + 1
  have high : toll M X I ≤ (X.card+I.card)*(M/b) := by
    unfold toll
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.div_le_div_left (by unfold b; omega) (Nat.succ_pos _)))
      (Nat.mul_le_mul_left _ (Nat.div_le_div_left (by unfold b; omega) (Nat.succ_pos _)))
  have room : 20*(2*divisor M+1)*(X.card+I.card) ≤ b := by
    refine (Nat.mul_le_mul_left _ cap).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_comm (20*(2*divisor M+1)) r, Nat.mul_assoc]
    exact budget.trans (Nat.le_succ _)
  unfold charge
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ high).trans ?_
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ room).trans (Nat.mul_div_le M b)

def ManyRoutes (rows : Family n p) : Prop :=
  let E := pieceIncidences rows univ
  let M := mass rows
  ∀ S ⊆ E, ∀ T ⊆ E, Disjoint S T → M ≤ 10*S.card → M ≤ 10*T.card →
    ∀ r, r * routeBudget M ≤ min n p →
      ∃ F, Packed E S T (16*divisor M) F ∧ F.card = r+1

theorem Minimum.many_routes (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (pos : 0 < mass rows) : ManyRoutes rows := by
  unfold ManyRoutes
  intro E M S sl T tr apart left right r budget
  apply pack apart
  intro X I cap
  have low := charge_small budget cap
  have big : M < 2^(4+1)*(min S.card T.card-charge M X I) := by
    change 0 < M at pos
    norm_num
    omega
  have route := h.connect ss legal sl tr (min_le_left _ _) (min_le_right _ _) big
  have eq : 16*divisor M = spanLength M 4 + spanLength M 4 := by unfold spanLength; omega
  rw [eq]
  exact route

end OnlineReachabilityPreservers.Comparison.Separator
