import OnlineReachabilityPreservers.WindowArcSelect

/-! The rank test on the original input gives equal lengths at half cutoff six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical
variable {out : Family n p} {Q : Fin p → Finset ℕ} {r d B : ℕ}

theorem charge_mono (part : ∀ i, (out i).Sublist (rows i)) :
    rankCharge src out Q ≤ rankCharge src rows Q := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro q _
  apply card_le_card
  intro a m
  obtain ⟨_,ne,x,xi,xa,lt⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_univ _,ne,x,(part i).subset xi,(part a).subset xa,lt⟩

theorem restrict_supply (ready : Ready src rows W 2) (part : ∀ i, (out i).Sublist (rows i)) :
    Ready src out W 2 := by
  intro i x on
  obtain ⟨u,l,S,walk,clean,len,hit,lt,dead,absent⟩ := ready ((part i).subset on)
  refine ⟨u,l,S,walk,clean,len,hit,lt,?_,fun j z h => absent _ _ ((part j).subset h)⟩
  intro j m
  have e := (part j).length_le
  rw [dead j m] at e
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)

theorem restrict_support (ss : ∀ i, (rows i).Nodup) (base : Support src rows 6)
    (part : ∀ i, (out i).Sublist (rows i)) : Support src out 6 := by
  refine ⟨fun i _ _ e => base.lift (listBefore_of_sublist (ss i) (part i) e),?_,base.free⟩
  intro i j x y ne xi xj yi yj
  exact base.one ne ((part i).subset xi) ((part j).subset xj)
    ((part i).subset yi) ((part j).subset yj)

theorem pay_cover (base : Support src rows 6) (all : mass rows ≤ touched src rows Q)
    (pay : rankCharge src rows Q ≤ 128 * B * mass rows) :
    mass rows ≤ 2 * mass (pool src rows W (256 * B + 1) Prod.fst) := by
  have le := (Nat.mul_le_mul_left (256 * B + 1 + 1) all).trans
    (budget (W:=W) base Q)
  let T := mass (pool src rows W (256 * B + 1) Prod.fst)
  change mass rows ≤ 2*T
  change _ ≤ rankCharge src rows Q + _ * T at le
  by_contra! lt
  have gap := Nat.mul_lt_mul_of_pos_left lt (show 0 < 128*B+1 by omega)
  nlinarith only [gap,le,pay]

def WindowTest (src : Family n p) (r B : ℕ) (Q : Fin p → Finset ℕ) : Prop :=
  let A := returning src Q (mass src/p)
  mass src ≤ r * mass A ∧ rankCharge src A Q ≤ B * mass A

def windowLoss (r B : ℕ) := 8 * (r * 128 * 2 * (4 * (256 * B + 1)))^2

/-- The rank test uses the unmodified family and its original path order. -/
theorem window_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (hp : 0 < p) (long : p ≤ mass src) (check : WindowTest src r B Q) :
    Flat n p 6 (mass src) (windowLoss r B) := by
  let W := mass src/p
  obtain ⟨rows,base,under,big,ready,all⟩ := select_returns ss free Q W
  have part (i) : (rows i).Sublist (src i) := (under i).trans List.filter_sublist
  have nd i := (part i).nodup (ss i)
  obtain ⟨many,low⟩ := check
  have pay : rankCharge src rows Q ≤ 128 * B * mass rows :=
    (charge_mono under).trans (low.trans ((Nat.mul_le_mul_left B big).trans_eq (by ring)))
  have cover := pay_cover (W:=W) base all pay
  obtain ⟨out,sub,cost,ok⟩ := cut nd (show 0 < 256 * B + 1 by omega) W src Prod.fst
  refine LastArc.flat ss (restrict_support nd base sub) (fun i => (sub i).trans (part i))
    (restrict_supply ready sub) hp long le_rfl ?_ ok
  simpa only [mul_assoc] using many.trans (Nat.mul_le_mul_left r (big.trans
    (Nat.mul_le_mul_left 128 (cover.trans (Nat.mul_le_mul_left 2 cost)))))

end OnlineReachabilityPreservers.LastArc
