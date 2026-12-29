import GreedyShortcuts.ChainCoverSolverWork
import GreedyShortcuts.ChainCoverPackedRequests
import MinCostFlow.Statement.Problem

/-! Semantic adapter between the cover's packed rows and the pinned
MinCostFlowAlmostLinear problem and answer formats. -/
namespace GreedyShortcuts.ChainCoverFlow.PriceInput.Request

open Finset

variable {n : ℕ} (R : Request n)

def instanceEdge (a : BoundedArc n) : MinCostFlow.Edge :=
  ⟨a.arc.tail.val, a.arc.head.val, 0, a.limit, a.arc.cost⟩

/-- Keep the packed vertex indices, row order, signed costs and supplies. -/
def externalInstance : MinCostFlow.Instance :=
  ⟨n, R.arcs.map instanceEdge, R.supply.toList⟩

theorem externalInstance_valid : R.externalInstance.IsValid := by
  constructor
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.arc.tail.isLt,a.arc.head.isLt⟩
  · simp [externalInstance]

@[simp] theorem externalInstance_rows : R.externalInstance.m = R.arcs.length := by
  simp [MinCostFlow.Instance.m,externalInstance]

def externalRow : R.Row ≃ Fin R.externalInstance.m :=
  finCongr R.externalInstance_rows.symm

private theorem externalEdge_at (i : R.Row) :
    R.externalInstance.edge (R.externalRow i) = instanceEdge (R.atRow i) := by
  simp only [MinCostFlow.Instance.edge,externalInstance,List.getElem_map]
  rfl

private theorem externalDemand_at (v : Fin n) : R.externalInstance.d v = R.supply[v.val] := by
  simp [MinCostFlow.Instance.d,externalInstance]

def externalFlow (q : R.Amounts) (i : Fin R.externalInstance.m) : ℝ :=
  q (R.externalRow.symm i)

/-- Integer row feasibility embeds into real feasibility and reflects it
for the nonnegative integral amounts prescribed by the cover request. -/
theorem externalFlow_feasible_iff (q : R.Amounts) :
    R.externalInstance.IsFeasible (R.externalFlow q) ↔ R.RowsFeasible q := by
  classical
  have hroute (v : Fin n) :
      (∑ j, (R.externalInstance.edge j).b v * R.externalFlow q j) =
        (((∑ i, if (R.ends i).1 = v then (q i : ℤ) else 0) -
          (∑ i, if (R.ends i).2 = v then (q i : ℤ) else 0) : ℤ) : ℝ) := by
    rw [← R.externalRow.sum_comp]
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [R.externalEdge_at]
    simp only [externalFlow,Equiv.symm_apply_apply,MinCostFlow.Edge.b,instanceEdge,ends]
    rw [sub_mul]
    simp only [Fin.val_inj,ite_mul,one_mul,zero_mul,
      eq_comm (a := v) (b := (R.atRow i).arc.tail),
      eq_comm (a := v) (b := (R.atRow i).arc.head)]
    by_cases ht : (R.atRow i).arc.tail = v <;> by_cases hh : (R.atRow i).arc.head = v <;>
      simp only [ht,hh,ite_true,ite_false]
  constructor
  · rintro ⟨hr,hcap⟩
    refine ⟨fun i => ?_,fun v => ?_⟩
    · have h := (hcap (R.externalRow i)).2
      rw [R.externalEdge_at] at h
      simpa [externalFlow,instanceEdge] using h
    · have h := hr v
      rw [hroute v,R.externalDemand_at] at h
      exact_mod_cast h
  · rintro ⟨hcap,hr⟩
    refine ⟨?_,fun j => ?_⟩
    · intro v
      let x : Fin n := v
      change (∑ j, (R.externalInstance.edge j).b x * R.externalFlow q j) =
        (R.externalInstance.d x : ℝ)
      rw [hroute x,R.externalDemand_at x]
      exact_mod_cast hr x
    · obtain ⟨i,rfl⟩ := R.externalRow.surjective j
      rw [R.externalEdge_at]
      simp [externalFlow,instanceEdge,hcap i]

theorem externalFlow_cost (q : R.Amounts) :
    R.externalInstance.cost (R.externalFlow q) = (R.RowsCost q : ℝ) := by
  unfold MinCostFlow.Instance.cost RowsCost
  rw [← R.externalRow.sum_comp,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [R.externalEdge_at]
  simp [externalFlow,instanceEdge,mul_comm]

/-- Encode a nonnegative response in the external solver's literal
success-answer layout, in the same order as the packed response. -/
def externalAnswer (values : List ℕ) : List ℕ :=
  1 :: values.flatMap (fun a => MinCostFlow.encodeInt R.externalInstance.limbWidth (Int.ofNat a))

/-- An external correct result on a feasible request has exactly the
external representation of some accepted packed optimum. -/
theorem externalAnswer_to_packed {out : List ℕ} (hFeas : ∃ q : R.Amounts, R.RowsFeasible q)
    (hOut : R.externalInstance.IsCorrectAnswer out) :
    ∃ values, out = R.externalAnswer values ∧ R.ReturnedOptimum values := by
  rcases hOut with ⟨_,hNo⟩ | ⟨f,hMin,hOut⟩
  · obtain ⟨p,hp⟩ := hFeas
    exact False.elim (hNo _ ((R.externalFlow_feasible_iff p).mpr hp))
  · have hNonnegative (j : Fin R.externalInstance.m) : 0 ≤ f j := by
      obtain ⟨i,rfl⟩ := R.externalRow.surjective j
      have h := (hMin.1.2 (R.externalRow i)).1
      rw [R.externalEdge_at] at h
      simpa [instanceEdge] using h
    let q : R.Amounts := fun i => (f (R.externalRow i)).toNat
    have hAmount (i : R.Row) : (q i : ℤ) = f (R.externalRow i) :=
      Int.toNat_of_nonneg (hNonnegative _)
    have hFlow : R.externalFlow q = fun j => (f j : ℝ) := by
      funext j
      obtain ⟨i,rfl⟩ := R.externalRow.surjective j
      simp only [externalFlow,Equiv.symm_apply_apply]
      exact_mod_cast hAmount i
    refine ⟨R.serialize q,?_,q,rfl,(R.externalFlow_feasible_iff q).mp (hFlow ▸ hMin.1),?_⟩
    · have hList : (List.finRange R.externalInstance.m).map f = (R.serialize q).map Int.ofNat := by
        apply List.ext_getElem
        · simp [serialize]
        · intro i hi hj
          simp only [serialize,List.getElem_map,List.getElem_finRange,List.getElem_ofFn]
          exact (hAmount ⟨i,by simpa [serialize] using hj⟩).symm
      rw [hOut]
      simpa only [externalAnswer,List.flatMap_map,Function.comp_apply] using
        congrArg (fun l => 1 :: l.flatMap (MinCostFlow.encodeInt R.externalInstance.limbWidth)) hList
    · intro p hp
      have hh := hMin.2 (R.externalFlow p) ((R.externalFlow_feasible_iff p).mpr hp)
      rw [← hFlow,R.externalFlow_cost,R.externalFlow_cost] at hh
      exact_mod_cast hh

/-- The external format uses a radix larger than the number of rows
plus one. This follows from the bit length of the instance header and
the fact that every mapped row contributes at least one bit. -/
theorem rows_lt_externalRadix : R.arcs.length+1 < 2^R.externalInstance.limbWidth := by
  have hrows : R.externalInstance.edges.length ≤ (R.externalInstance.edges.map MinCostFlow.Edge.bits).sum := by
    induction R.externalInstance.edges with
    | nil => simp
    | cons e rest ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons] at *
      have hb : 1 ≤ e.bits := by unfold MinCostFlow.Edge.bits MinCostFlow.intBits; omega
      omega
  have hheader : 2 ≤ MinCostFlow.intBits R.externalInstance.n := by unfold MinCostFlow.intBits; omega
  have hbits : R.arcs.length+1 ≤ R.externalInstance.bitLength := by
    have hlen : R.externalInstance.edges.length = R.arcs.length := R.externalInstance_rows
    unfold MinCostFlow.Instance.bitLength
    omega
  exact hbits.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)

private def decodeAmounts : List ℕ → Option (List ℕ)
  | [] => some []
  | 0 :: 0 :: rest => (decodeAmounts rest).map (fun tail => 0 :: tail)
  | 0 :: 1 :: a :: rest => (decodeAmounts rest).map (fun tail => a :: tail)
  | _ => none

/-- The response tag is followed by nonnegative amounts with one limb,
or zero limbs for zero. Generated requests have this amount range. -/
def decodeExternalAnswer : List ℕ → Option (List ℕ)
  | 1 :: data => decodeAmounts data
  | _ => none

private theorem decodeAmounts_flatMap (width : ℕ) (values : List ℕ)
    (hsize : ∀ a ∈ values, a < 2^width) :
    decodeAmounts (values.flatMap (fun a => MinCostFlow.encodeInt width (Int.ofNat a))) = some values := by
  induction values with
  | nil => rfl
  | cons a tail ih =>
    have ha := hsize a List.mem_cons_self
    have ht := ih (fun b hb => hsize b (List.mem_cons_of_mem a hb))
    by_cases hz : a = 0
    · subst a
      have hWord : MinCostFlow.encodeInt width (Int.ofNat 0) = [0,0] := by
        simp [MinCostFlow.encodeInt]
      rw [List.flatMap_cons,hWord]
      simp only [List.cons_append,List.nil_append,decodeAmounts,ht,Option.map_some]
    · have hSign : ¬ (Int.ofNat a < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have hWord : MinCostFlow.encodeInt width (Int.ofNat a) = [0,1,a] := by
        unfold MinCostFlow.encodeInt
        rw [ite_eq_right hSign]
        change 0 :: (Nat.digits (2^width) a).length :: Nat.digits (2^width) a = _
        rw [Nat.digits_of_lt _ _ hz ha]
        rfl
      rw [List.flatMap_cons,hWord]
      simp only [List.cons_append,List.nil_append,decodeAmounts,ht,Option.map_some]

/-- Accepted external answers decode to exact optima for the wrapper's
packed problem if its row limits are at most the row count plus one. -/
theorem decode_external_correctAnswer {out : List ℕ}
    (hLimit : ∀ a ∈ R.arcs, a.limit ≤ R.arcs.length+1)
    (hFeas : ∃ q : R.Amounts, R.RowsFeasible q) (hOut : R.externalInstance.IsCorrectAnswer out) :
    ∃ values, decodeExternalAnswer out = some values ∧ R.ReturnedOptimum values := by
  obtain ⟨values,heq,hopt⟩ := R.externalAnswer_to_packed hFeas hOut
  refine ⟨values,?_,hopt⟩
  rw [heq,externalAnswer,decodeExternalAnswer]
  apply decodeAmounts_flatMap
  intro a ha
  obtain ⟨q,rfl,hq⟩ := hopt
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have hi : R.atRow i ∈ R.arcs := List.getElem_mem i.isLt
  exact ((hq.1.1 i).trans (hLimit _ hi)).trans_lt R.rows_lt_externalRadix

private theorem foldMax_le (xs : List ℕ) (bound : ℕ) (h : ∀ x ∈ xs, x ≤ bound) :
    xs.foldr max 0 ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons head rest ih =>
    exact max_le (h head List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem head hx)))

/-- The same request data bound applies to the external solver's exact
parameters, including the stored supplies and the zero lower bounds. -/
theorem externalInstance_dataBound {U C : ℕ} (h : R.DataBound U C) :
    R.externalInstance.maxCapacity ≤ U ∧ R.externalInstance.maxCost ≤ C := by
  constructor
  · unfold MinCostFlow.Instance.maxCapacity
    apply foldMax_le
    intro x hx
    simp only [externalInstance,List.map_map,List.mem_append,List.mem_map,Function.comp_apply] at hx
    rcases hx with ⟨a,ha,rfl⟩ | ⟨s,hs,rfl⟩
    · simpa [instanceEdge] using h.capacity a ha
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hs
      let v : Fin n := ⟨i.val,by simpa using i.isLt⟩
      have hs' : R.supply[v.val] = s := by
        simpa only [v,List.get_eq_getElem,Vector.getElem_toList] using hi
      rw [← hs']
      exact h.supply v
  · unfold MinCostFlow.Instance.maxCost
    apply foldMax_le
    intro x hx
    simp only [externalInstance,List.map_map,List.mem_map,Function.comp_apply] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    exact h.cost a ha

private def readExternalAmounts (width : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, [] => some []
  | k+1, 0 :: count :: rest =>
    let digits := rest.take count
    if digits.length = count then
      (readExternalAmounts width k (rest.drop count)).map
        (fun tail => Nat.ofDigits (2^width) digits :: tail)
    else none
  | _, _ => none

/-- Decode arbitrary nonnegative amounts, checking the number of rows
and consuming exactly the supplied words. -/
def readExternalAnswer (out : List ℕ) : Option (List ℕ) :=
  match out with
  | 1 :: data => readExternalAmounts R.externalInstance.limbWidth R.arcs.length data
  | _ => none

private theorem readExternalAmounts_flatMap (width : ℕ) (values : List ℕ) :
    readExternalAmounts width values.length
      (values.flatMap (fun a => MinCostFlow.encodeInt width (Int.ofNat a))) = some values := by
  induction values with
  | nil => rfl
  | cons a tail ih =>
    let digits := Nat.digits (2^width) a
    let suffix := tail.flatMap (fun a => MinCostFlow.encodeInt width (Int.ofNat a))
    have hSign : ¬ (Int.ofNat a < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    have hWord : MinCostFlow.encodeInt width (Int.ofNat a) = 0 :: digits.length :: digits := by
      unfold MinCostFlow.encodeInt
      rw [ite_eq_right hSign]
      rfl
    have hDigits : Nat.ofDigits (2^width) digits = a := Nat.ofDigits_digits _ _
    simp only [List.length_cons,List.flatMap_cons,hWord,List.cons_append]
    change readExternalAmounts width (tail.length+1) (0 :: digits.length :: (digits++suffix)) = _
    simp only [readExternalAmounts,List.take_left,eq_self,ite_true,List.drop_left,hDigits]
    exact congrArg (Option.map (a :: ·)) ih

theorem readExternalAnswer_canonical (values : List ℕ) (hcount : values.length = R.arcs.length) :
    R.readExternalAnswer (R.externalAnswer values) = some values := by
  rw [externalAnswer,readExternalAnswer,← hcount]
  exact readExternalAmounts_flatMap _ _

/-- A correct solver response decodes to the exact packed contract.
The theorem covers arbitrary capacities as well as the smaller requests
generated by the chain-cover reduction. -/
theorem read_external_correctAnswer {out : List ℕ}
    (hFeas : ∃ q : R.Amounts, R.RowsFeasible q) (hOut : R.externalInstance.IsCorrectAnswer out) :
    ∃ values, R.readExternalAnswer out = some values ∧ R.ReturnedOptimum values := by
  obtain ⟨values,heq,hopt⟩ := R.externalAnswer_to_packed hFeas hOut
  have hcount : values.length = R.arcs.length := by
    obtain ⟨q,rfl,_⟩ := hopt
    simp [serialize]
  exact ⟨values,heq ▸ R.readExternalAnswer_canonical values hcount,hopt⟩

end GreedyShortcuts.ChainCoverFlow.PriceInput.Request
