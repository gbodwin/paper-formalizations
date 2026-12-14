import OnlineReachabilityPreservers.SlenderCharge

/-! Fit the shortened blocks within the two starting budgets at the
original averages. Full exclusion permits one extra level. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

variable {M q b v : ℕ}

structure Fits (n p h M q b : ℕ) : Prop where
  wide : 8*p ≤ M
  large : 40*cost h*max n q ≤ M
  power : (40*cost h)^4*(n^2*b*q^2) ≤ M^4

theorem Fits.tall (r : Fits n p h M q b) (pos : 0 < h) : 8*n ≤ M := by
  have a : 0 < cost h := by unfold cost; positivity
  exact (Nat.mul_le_mul (by omega : 8 ≤ 40*cost h) (le_max_left ..)).trans r.large

theorem Fits.adjust {u t : ℕ} (r : Fits n p h M q b)
    (room : v ≤ 2*n) (few : u ≤ q) (lim : t ≤ b) :
    20*cost h*max v u ≤ M ∧ (20*cost h)^4*(v^2*t*u^2) ≤ M^4 := by
  constructor
  · calc
      _ ≤ 20*cost h*(2*max n q) := Nat.mul_le_mul_left _ (by omega)
      _ = 40*cost h*max n q := by ring
      _ ≤ M := r.large
  calc
    _ ≤ (20*cost h)^4*((2*n)^2*b*q^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left room _) lim)
        (Nat.pow_le_pow_left few _))
    _ ≤ (40*cost h)^4*(n^2*b*q^2) := by ring_nf; omega
    _ ≤ M^4 := r.power

def cutoff (half : Bool) (h : ℕ) := if half then h+4 else h+5

theorem budget {V : Type} [LinearOrder V] [Fintype V] (half : Bool) (rows : Fin p → List V)
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : localOrderAdmissible half (cutoff half h) rows)
    (hn : 0 < n) (hp : 0 < p) (vRoom : 31*Fintype.card V ≤ 39*n)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M/n)
    (mass : (∑ i, (rows i).length) ≤ M) (share : 9*M ≤ 10*(∑ i, (rows i).length))
    (r : Fits n p h M q b) (few : (eligible rows (4*M/p)).card ≤ q)
    (lim : slots rows (4*M/p) ≤ b) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half (cutoff half h) clean ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let W := 4*M/p
  have tall := r.tall (by omega)
  have wide := r.wide
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have small : HalfBridgeFree (Before rows) (h+4) := by
    cases half
    · change BridgeFree (Before rows) (h+5) at free
      exact fun _ le => free.halfFree (le.trans (by omega))
    exact free
  obtain ⟨dense,power⟩ := r.adjust (show Fintype.card V ≤ 2*n by omega) few lim
  obtain ⟨kept,sub,ok,safe,paid⟩ := Slender.split_loss ss large small dense power
  have legal : localOrderAdmissible half (cutoff half h) kept := by
    cases half
    · exact safe.full ss (fun j => (sub j).trans List.filter_sublist)
        (fun {i j _} ne same l t => splitListPaths_disjoint ne same
          ((sub i).subset l) ((sub j).subset t)) large free
    exact ok
  have fit : 31*Fintype.card (ListBlockIndex rows W) ≤ 39*p := by
    have slots := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at slots
    have lim : Fintype.card (ListBlockIndex rows W) ≤ p+M/W :=
      slots.trans (Nat.add_le_add_left (Nat.div_le_div_right mass) p)
    have b : 31*(M/W) ≤ 8*p := Splice.room hp (by omega)
    omega
  have nd (i) := (sub i).nodup (List.filter_sublist.nodup (ss i.fst))
  have cap (v) : (occurrences (fun i => (kept i).toFinset) v).card ≤ 4*M/n := by
    refine (card_le_card ?_).trans ((splitListPaths_degree rows W v).trans (degree v))
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
  have upper : (∑ i, (kept i).length) ≤ M :=
    (sum_le_sum fun i _ => (sub i).length_le).trans ((splitListPaths_size rows ss W).trans_le mass)
  exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := half) (k := cutoff half h)
    kept nd legal hn hp (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    vRoom fit (fun i => (sub i).length_le.trans (localPathBlock_length _ (ss i.fst) pos _))
    cap upper (by omega)

end OnlineReachabilityPreservers.Slender
