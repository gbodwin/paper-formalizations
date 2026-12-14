import OnlineReachabilityPreservers.ZShiftLimit

/-! Choose the first width just above half the average. In the
quiet case split high degree vertices before splitting paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset Comparison RowBand FixedReturn
local notation "Before" => SourceAudit.BeforeIn
variable {n p k K g : ℕ} {rows : Family n p}

theorem slots (hp : 0 < p) (rows : Family n p) :
    Fintype.card (ListBlockIndex rows (mass rows / p / 2 + 1)) ≤ 3*p := by
  let M := mass rows
  let B := M/p/2+1
  have pos : 0 < B := Nat.succ_pos _
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  simp only [Fintype.card_fin] at bound
  have le : (∑ i, (rows i).toFinset.card) ≤ M :=
    sum_le_sum fun _ _ => List.toFinset_card_le _
  have twice : M/B ≤ 2*p := by
    have a : M < p*(M/p+1) := Nat.lt_mul_div_succ M hp
    have b : M/p+1 ≤ 2*B := by unfold B; omega
    have l := a.le.trans (Nat.mul_le_mul_left _ b)
    rw [← mul_assoc,mul_comm p 2] at l
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans l) pos
  exact bound.trans ((Nat.add_le_add_left ((Nat.div_le_div_right le).trans twice) p).trans
    (by omega))

def payment (k : ℕ) := 1 * price (k-4)
def loss (k g : ℕ) := max 1 (max (payment k * 4096 * (1152*523))
  (max (payment k) (charge 4 (8*(payment k * expense k g*2)^2))))

theorem transfer (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) K)
    (hn : 0 < n) (hp : 0 < p) (pm : 0 < mass rows) (pg : 0 < g)
    (prune : g*(g+1)+1 ≤ K) (size : 6 ≤ k) (fit : k ≤ 2*g+6) (vol : 2*k-2 ≤ K) :
    Clean n p k (mass rows) (loss k g) := by
  let M := mass rows
  by_cases long : p ≤ M
  case neg =>
    exact OrderedExpansion.from_full (Cascade.linear (k := k) (C := 1) hn hp pm (by decide)
      (by change M ≤ 1 * max n p; omega)) le_rfl (le_max_left ..)
  have share : M ≤ 1 * ∑ i, (rows i).toFinset.card := by
    simp only [one_mul,List.toFinset_card_of_nodup (ss _)]
    exact le_rfl
  rcases choice ss free (by omega : 2*(k-4)+6 ≤ K) (by omega) hn hp (slots hp rows)
    (fun i => Subset.rfl) le_rfl pm share with full|⟨T,incl,keep,safe⟩
  · exact OrderedExpansion.from_full full (by omega) ((le_max_left ..).trans (le_max_right ..))
  let paths (i) := (rows i).filter fun x => decide (x ∈ T i)
  have part (i) : (paths i).Sublist (rows i) := List.filter_sublist
  have nd (i) := (part i).nodup (ss i)
  have mem (i x) : x ∈ paths i ↔ x ∈ T i := by
    simp only [paths,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun on => ⟨List.mem_toFinset.mp (incl i on),on⟩⟩
  have pay : M ≤ payment k * mass paths := by
    have card (i) : (T i).card = (paths i).length := by
      rw [← List.toFinset_card_of_nodup (nd i)]
      exact congrArg Finset.card (by ext x; rw [List.mem_toFinset,mem])
    simp only [card] at keep
    exact keep
  by_cases dense : n ≤ mass paths
  case neg =>
    have small := pay.trans (Nat.mul_le_mul_left _ (show mass paths ≤ max n p by omega))
    have pos : 0 < payment k := Nat.pos_of_mul_pos_right (pm.trans_le pay)
    exact OrderedExpansion.from_full (Cascade.linear (k := k) hn hp pm pos small) le_rfl
      (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  have legal : HalfBridgeFree (Before paths) K :=
    localOrderAdmissible_of_sublist (half := true) (k := K) ss part free
  have cap : mass paths ≤ M := sum_le_sum fun i _ => (part i).length_le
  obtain ⟨v,hv,q,hq,w,s,l,lo,hi,caps⟩ :=
    degree ss part (fun i x => (mem i x).mp) hp long cap pay
      (limit nd legal hn dense pg prune size fit vol) safe
  exact ⟨v,hv,q,hq,w,s,l,lo.trans (Nat.mul_le_mul_right _
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))),hi,caps⟩

end OnlineReachabilityPreservers.ShiftWidth
