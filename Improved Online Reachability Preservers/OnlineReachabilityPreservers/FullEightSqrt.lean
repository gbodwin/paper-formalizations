import OnlineReachabilityPreservers.FullEightAssemble

/-! Full cutoff eight at output averages with square-root logarithmic loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset

/-- For dense inputs the relevant length ratio uses the guaranteed
mass after the three preliminary restrictions. -/
def fullEightSqrtLoss (n p M : ℕ) : ℕ :=
  let t := Nat.sqrt (Nat.log 2 (n/((M/31250)/p))) + 1
  31250*(16*((3200*t)*(4*6420)))

/-- The benchmark here is the input's own full-eight mass. All four
regularity bounds are computed at the output averages. -/
theorem regularization_list_output_average_full_eight_sqrt_log {n p : ℕ}
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 8) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ fullEightSqrtLoss n p M*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  let t := Nat.sqrt (Nat.log 2 (n/((M/31250)/p))) + 1
  have ht : 0 < t := Nat.succ_pos _
  by_cases small : M ≤ 31250 * max n p
  · have bound : M ≤ 31250 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 8) false
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    have low : 31250 ≤ fullEightSqrtLoss n p M := by
      change 31250 ≤ 31250*(16*((3200*t)*(4*6420)))
      omega
    exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ low),cap,caps⟩
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : BridgeFree (Before base) 8 := removeOppositeIntersections_fullFree ss free
  have half : (∑ i, (rows i).length) ≤ 2 * ∑ i, (base i).length :=
    removeOppositeIntersections_mass ss free.halfFree (by decide)
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} ne => removeOppositeIntersections_unique ss free.halfFree (by decide) ne
  obtain ⟨kept,inside,mass,safe⟩ := exists_full_seven_triangle_cut (rows := base) nd (@one) (fun _ h => ok (by omega))
  have simple (i) := (inside i).nodup (nd i)
  have legal : BridgeFree (Before kept) 8 :=
    localOrderAdmissible_of_sublist (paths := base) (kept := kept) (k := 8) (half := false) nd inside ok
  have uniq {i j x y} (ne : i ≠ j) (a : x ∈ kept i) (b : x ∈ kept j)
      (c : y ∈ kept i) (d : y ∈ kept j) : x = y :=
    one ne ((inside i).subset a) ((inside j).subset b) ((inside i).subset c) ((inside j).subset d)
  obtain ⟨core,part,share,f,ranked⟩ :=
    exists_eight_ranked kept simple (@uniq) (fun _ h => legal (by omega)) safe
  have triangle : NoDirectedComparisonTriangle core :=
    safe.of_projection (copies := core) id id
      (fun {i _ _} => listBefore_of_sublist (paths := kept) (cut := core) (simple i) (part i))
  have final : BridgeFree (Before core) 8 :=
    localOrderAdmissible_of_sublist (paths := kept) (kept := core) (k := 8) (half := false)
      simple part legal
  let K := ∑ i, (core i).length
  have lower : M ≤ 31250*K :=
    half.trans ((Nat.mul_le_mul_left 2 (mass.trans (Nat.mul_le_mul_left 25 share))).trans_eq
      (by rw [← mul_assoc,← mul_assoc]; rfl))
  have upper : K ≤ M := sum_le_sum fun i _ =>
    ((part i).trans ((inside i).trans (sub i))).length_le
  have size : n/((M/31250)/p) < 2^(t*t) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))
  have short (i) : (core i).length/(K/p) < 2^(t*t) := by
    have bounded : (core i).length ≤ n := by
      simpa only [List.toFinset_card_of_nodup ((part i).nodup (simple i)),Fintype.card_fin]
        using card_le_univ (core i).toFinset
    have pos : 0 < (M/31250)/p := Nat.div_pos (by omega) hp
    exact (Nat.div_le_div_right bounded).trans_lt
      ((Nat.div_le_div_left (Nat.div_le_div_right (show M/31250 ≤ K by omega)) pos).trans_lt size)
  obtain ⟨v,hv,q,hq,out,ndout,okout,gain,cap,caps⟩ :=
    ranked.assemble (fun i => (part i).nodup (simple i))
      (fun {i j _ _} ne a b c d => uniq ne ((part i).subset a) ((part j).subset b)
        ((part i).subset c) ((part j).subset d))
      triangle final hn hp (show n ≤ K by omega) (by omega) rfl ht short
  exact ⟨v,hv,q,hq,out,ndout,okout,lower.trans
    ((Nat.mul_le_mul_left 31250 gain).trans_eq (by rw [← mul_assoc]; rfl)),cap.trans upper,caps⟩

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_full_eight_sqrt_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ BridgeFree (Before rows) 8 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → BridgeFree (Before other) 8 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
        M ≤ fullEightSqrtLoss n p M*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 8 false hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_full_eight_sqrt_log
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_full_eight_sqrt_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ BridgeFree (Before paths) 8) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 8 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → BridgeFree (Before other) 8 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        BridgeFree (Before clean) 8 ∧
        M ≤ (18*fullEightSqrtLoss n p M)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 8) false hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := false) (k := 8)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => regularization_list_output_average_full_eight_sqrt_log
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
