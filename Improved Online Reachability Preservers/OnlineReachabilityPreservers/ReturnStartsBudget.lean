import OnlineReachabilityPreservers.ReturnStartsScale

/-! Combine the bound on path splitting with an earlier degree
reduction. Both caps are measured against the input mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h q : ℕ}

structure Range (n p h M q : ℕ) : Prop where
  large : 40*factor h*max n p ≤ M
  power : (40*factor h)^4*(n^2*p^2*q) ≤ M^4
  tall : 8*n ≤ M
  wide : 8*p ≤ M

theorem Range.of_size (pos : 0 < h) (large : 40*factor h*max n p ≤ M)
    (power : (40*factor h)^4*(n^2*p^2*q) ≤ M^4) : Range n p h M q := by
  have a : 0 < factor h := by unfold factor; positivity
  have b := (Nat.mul_le_mul_right (max n p) (by omega : 8 ≤ 40*factor h)).trans large
  exact ⟨large,power,by omega,by omega⟩

theorem Range.few (pos : 0 < h) (few : p^2*q ≤ (max n p)^2)
    (high : 40*factor h*max n p ≤ M) : Range n p h M q := by
  refine of_size pos high ?_
  calc
    _ = (40*factor h)^4*(n^2*(p^2*q)) := by ring
    _ ≤ (40*factor h)^4*((max n p)^2*(max n p)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left ..) _) few)
    _ = (40*factor h*max n p)^4 := by ring
    _ ≤ M^4 := Nat.pow_le_pow_left high _

theorem Range.small (pos : 0 < h) (few : p^3 ≤ n^2) (le : q ≤ p)
    (high : 40*factor h*n ≤ M) : Range n p h M q := by
  have pn : p ≤ n := by
    by_cases hp : 0 < p
    · exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans few)
    omega
  apply Range.few pos _ (by rwa [max_eq_left pn])
  rw [max_eq_left pn]
  exact (Nat.mul_le_mul_left _ le).trans (by rwa [← pow_succ])

theorem Range.averages (r : Range n p h M q) : 8*n ≤ M ∧ 8*p ≤ M := ⟨r.tall,r.wide⟩

theorem Range.adjust {v : ℕ} (r : Range n p h M q) (le : v ≤ 2*n) :
    20 * factor h * max v p ≤ M ∧ (20 * factor h)^4 * (v^2*p^2*q) ≤ M^4 := by
  constructor
  · calc
      _ ≤ 20*factor h*(2*max n p) := Nat.mul_le_mul_left _ (by omega)
      _ = 40*factor h*max n p := by ring
      _ ≤ M := r.large
  calc
    _ ≤ (20*factor h)^4*((2*n)^2*p^2*q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)))
    _ ≤ (40*factor h)^4*(n^2*p^2*q) := by ring_nf; omega
    _ ≤ M^4 := r.power

theorem budget {V : Type} [LinearOrder V] [Fintype V] (rows : Fin p → List V)
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (vRoom : 31*Fintype.card V ≤ 39*n)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ 4*M/n)
    (mass : (∑ i, (rows i).length) ≤ M) (share : 9*M ≤ 10*(∑ i, (rows i).length))
    (range : Range n p h M q) (few : (eligible rows (4*M/p)).card ≤ q) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  let W := 4*M/p
  obtain ⟨tall,wide⟩ := range.averages
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have fitW : (∑ i, (rows i).length) ≤ 2*p*W := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [mul_add,mul_one] at t
    rw [mul_assoc]
    unfold W
    omega
  obtain ⟨dense,power⟩ := range.adjust (show Fintype.card V ≤ 2*n by omega)
  obtain ⟨kept,sub,ok,_,paid⟩ := split_loss ss large free hp pos fitW dense
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ few)).trans power)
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
  exact regularization_list_frozen_after_caps_with_ratios_of_mass (half := true) (k := h+4)
    kept nd ok hn hp (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    vRoom fit (fun i => (sub i).length_le.trans (localPathBlock_length _ (ss i.fst) pos _))
    cap upper (by omega)

end OnlineReachabilityPreservers.AllCrossings
