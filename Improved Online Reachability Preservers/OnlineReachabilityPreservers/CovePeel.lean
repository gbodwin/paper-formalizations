import OnlineReachabilityPreservers.CoveThin

/-! Recompute the routes and the block indices after every deletion.
The width stays fixed at the original average. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
open scoped Classical

noncomputable def peel (src : Family n p) (W k b : ℕ) : ℕ → Family n p
  | 0 => src
  | d+1 => fun i =>
    let cur := peel src W k b d
    (cur i).filter fun z => decide (Fan cur cur W k b i z)

theorem step {d : ℕ} {i : Fin p} {z : Fin n} :
    z ∈ peel src W k b (d+1) i ↔ z ∈ peel src W k b d i ∧
      Fan (peel src W k b d) (peel src W k b d) W k b i z := by
  simp [peel]

theorem earlier (src : Family n p) (W k b d : ℕ) (i : Fin p) :
    (peel src W k b d i).Sublist (src i) := by
  induction d with
  | zero => simp [peel]
  | succ d ih => exact List.filter_sublist.trans ih

theorem balance (src : Family n p) (W k b d : ℕ) :
    mass (peel src W k b d) =
      mass (peel src W k b (d+1)) + mass (thin (peel src W k b d) W k b) := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let cur := peel src W k b d
  let P (z) := Fan cur cur W k b i z
  have eq (l : List (Fin n)) : l.length = (l.filter fun z => decide (P z)).length +
      (l.filter fun z => decide (¬ P z)).length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      by_cases h : P z <;> simp [h] at ih ⊢ <;> omega
  exact eq (cur i)

/-- Each round has a strict bound on the mass lost, simultaneously
for every choice of ordered sublists of the original rows. -/
theorem persistence (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ mass rows) (pb : 0 < b)
    (fail : ¬ Flat n p k (mass rows) (fee k b r))
    (sub : ∀ i, (src i).Sublist (rows i)) {d : ℕ} (pd : 0 < d) :
    r * mass src < r * mass (peel src (mass rows/p) k b d) + d * mass rows := by
  let W := mass rows/p
  have bound (j : ℕ) : r * mass (thin (peel src W k b j) W k b) < mass rows := by
    have inc i := (earlier src W k b j i).trans (sub i)
    exact lt_of_not_ge fun big => fail (flat (fun i => (inc i).nodup (ss i))
      (localOrderAdmissible_of_sublist (half:=true) ss inc ok) lo hp long
      (sum_le_sum fun i _ => (inc i).length_le) pb big)
  suffices all : ∀ j, r * mass src ≤ r * mass (peel src W k b j) + j * mass rows by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
    have prev := all j
    rw [balance src W k b j,mul_add] at prev
    rw [Nat.succ_mul]
    have lt := bound j
    rw [show j.succ = j+1 from rfl]
    unfold W at *
    omega
  intro j
  induction j with
  | zero => simp [peel]
  | succ j ih =>
    rw [balance src W k b j,mul_add] at ih
    rw [Nat.succ_mul]
    have lt := bound j
    omega

end OnlineReachabilityPreservers.Cove
