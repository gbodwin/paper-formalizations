import OnlineReachabilityPreservers.ReturnStartsSplit

/-! With an arbitrary accuracy parameter R, erase at most M/R
positions before trimming the occupied block slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

variable {V : Type} [LinearOrder V] [Fintype V] {rows : Fin p → List V} {M R : ℕ}

theorem charge (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (pos : 0 < h) (hp : 0 < p) (width : 0 < W)
    (fit : (∑ i, (rows i).length) ≤ 2*p*W)
    (large : R * factor h * max (Fintype.card V) p ≤ M)
    (power : (R * factor h)^4 * ((Fintype.card V)^2*p^2*(eligible rows W).card) ≤ M^4) :
    R * (∑ i, (starts rows W h i).length) ≤ M := by
  by_cases nonempty : Nonempty V
  · obtain ⟨out,nd,ok,len,part⟩ := encode ss free W h
    have slots : Fintype.card (ListBlockIndex out W) ≤ 3*p := by
      have b := blockIndex_card_precise (fun i => (out i).toFinset) width
      simp only [Fintype.card_fin,List.toFinset_card_of_nodup (nd _),len] at b
      have l : (∑ i, (rows i).length) / W ≤ 2*p :=
        Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans fit) width
      exact b.trans (by omega)
    refine (Nat.mul_le_mul_left R (sum_le_sum fun i _ => part i)).trans ?_
    rcases count nd ok pos (Fintype.card_pos_iff.mpr nonempty) hp slots with small|bound
    · rw [mul_assoc] at large
      exact (Nat.mul_le_mul_left _ small).trans large
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [mul_pow] at power ⊢
    rw [mul_assoc] at power
    have eq : eligible out W = eligible rows W := by
      ext i
      simp only [eligible,mem_filter,len]
    rw [eq] at bound
    exact (Nat.mul_le_mul_left _ bound).trans power
  have empty (i) : starts rows W h i = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x _ => nonempty ⟨x⟩
  simp [empty]

theorem split_loss (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (hp : 0 < p) (width : 0 < W)
    (fit : (∑ i, (rows i).length) ≤ 2*p*W)
    (dense : R * factor h * max (Fintype.card V) p ≤ M)
    (power : (R * factor h)^4 * ((Fintype.card V)^2*p^2*(eligible rows W).card) ≤ M^4) :
    ∃ pieces : ListBlockIndex rows W → List V,
      (∀ j, (pieces j).Sublist (splitListPaths rows W j)) ∧
      HalfBridgeFree (Before pieces) (h+4) ∧ Splice.Safe rows pieces Sigma.fst h ∧
      R*(∑ i, (rows i).length) ≤ R*(∑ j, (pieces j).length) + M := by
  obtain ⟨pieces,sub,ok,safe,paid⟩ := split ss large free W
  have le := Nat.mul_le_mul_left R paid
  rw [mul_add] at le
  exact ⟨pieces,sub,ok,safe,le.trans (Nat.add_le_add le_rfl
    (charge ss free (by omega) hp width fit dense power))⟩

/-- At p³ ≤ n², a single lower bound on the starting degree suffices
for this path split. There is no assumption on the maximum degree. -/
theorem narrow (ss : ∀ i, (src i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before src) (h+4)) (hp : 0 < p) (small : p^3 ≤ n^2)
    (long : p ≤ ∑ i, (src i).length)
    (dense : R * factor h * n ≤ ∑ i, (src i).length) :
    let M := ∑ i, (src i).length
    let w := M/p
    ∃ pieces : ListBlockIndex src w → List (Fin n),
      (∀ j, (pieces j).Sublist (splitListPaths src w j)) ∧
      HalfBridgeFree (Before pieces) (h+4) ∧ Splice.Safe src pieces Sigma.fst h ∧
      R*M ≤ R*(∑ j, (pieces j).length) + M := by
  intro M w
  have pn : p ≤ n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans small)
  have width : 0 < w := Nat.div_pos long hp
  have fit : M ≤ 2*p*w := by
    have b := Nat.lt_mul_div_succ M hp
    rw [mul_add,mul_one] at b
    have c : p ≤ p*(M/p) := Nat.le_mul_of_pos_right _ width
    rw [mul_assoc]
    unfold w
    omega
  refine split_loss ss large free hp width fit ?_ ?_
  · rwa [Fintype.card_fin,max_eq_left pn]
  rw [Fintype.card_fin]
  calc
    _ ≤ (R * factor h)^4 * (n^2*p^2*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (eligible_le ..))
    _ = (R * factor h)^4 * (n^2*p^3) := by ring
    _ ≤ (R * factor h)^4 * (n^2*n^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = (R * factor h * n)^4 := by ring
    _ ≤ M^4 := Nat.pow_le_pow_left dense _

end OnlineReachabilityPreservers.AllCrossings
