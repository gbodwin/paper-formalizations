import PackedRequestBridge

namespace GreedyShortcuts.ChainCoverFlow.PriceInput.Request

open MinCostFlow

private theorem smallInt_words (width : ℕ) (z : ℤ) (hz : z.natAbs < 2^width) :
    (encodeInt width z).length ≤ 3 := by
  unfold encodeInt
  by_cases h : z.natAbs = 0
  · simp [h]
  · simp [Nat.digits_of_lt _ _ h hz]

private theorem flatMap_words {α : Type*} (xs : List α) (encode : α → List ℕ) (bound : ℕ)
    (h : ∀ x ∈ xs, (encode x).length ≤ bound) : (xs.flatMap encode).length ≤ bound*xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy))) |>.trans_eq (Nat.add_comm _ _)

variable {n : ℕ} (R : Request n)

/-- Every signed integer in a generated solver request fits in one
limb. Upper capacities, signed costs and demands have at most three
encoded words, and the zero lower capacity has two. -/
theorem externalInput_words (hData : R.DataBound (R.arcs.length+1) 1) :
    R.externalInstance.encode.length ≤ 3+10*R.arcs.length+3*n := by
  let I := R.externalInstance
  let width := I.limbWidth
  have hRadix := R.rows_lt_externalRadix
  have hArcWord (e : Edge) (he : e ∈ I.edges) : (e.encode width).length ≤ 10 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hCap : (encodeInt width (a.limit : ℤ)).length ≤ 3 :=
      smallInt_words _ _ (by simpa using (hData.capacity a ha).trans_lt hRadix)
    have hCost : (encodeInt width a.arc.cost).length ≤ 3 :=
      smallInt_words _ _ (((hData.cost a ha).trans (Nat.succ_le_succ (Nat.zero_le _))).trans_lt hRadix)
    have hZero : (encodeInt width (0 : ℤ)).length = 2 := by simp [encodeInt]
    simp only [Edge.encode,instanceEdge,List.length_cons,List.length_append,hZero]
    omega
  have hDemandWord (d : ℤ) (hd : d ∈ I.demand) : (encodeInt width d).length ≤ 3 := by
    change d ∈ R.supply.toList at hd
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
    let v : Fin n := ⟨i.val,by simpa using i.isLt⟩
    have hEq : R.supply[v.val] = d := by
      simpa only [v,List.get_eq_getElem,Vector.getElem_toList] using hi
    rw [← hEq]
    exact smallInt_words _ _ ((hData.supply v).trans_lt hRadix)
  change I.encode.length ≤ _
  have hEdges := flatMap_words I.edges (fun e => e.encode width) 10 hArcWord
  change (I.edges.flatMap (Edge.encode width)).length ≤ 10*I.edges.length at hEdges
  have hDemand := flatMap_words I.demand (encodeInt width) 3 hDemandWord
  have hM : I.edges.length = R.arcs.length := R.externalInstance_rows
  have hN : I.demand.length = n := R.externalInstance_valid.2
  rw [hM] at hEdges
  rw [hN] at hDemand
  simp only [Instance.encode,List.length_cons,List.length_append,← show width = I.limbWidth from rfl]
  omega

/-- A successful response for either generated request carries at most
three encoded words per row in addition to the answer tag. -/
theorem externalOutput_words {out : List ℕ} (hData : R.DataBound (R.arcs.length+1) 1)
    (hFeas : ∃ q : R.Amounts, R.RowsFeasible q) (hOut : R.externalInstance.IsCorrectAnswer out) :
    out.length ≤ 1+3*R.arcs.length := by
  obtain ⟨values,heq,q,rfl,hOpt⟩ := R.externalAnswer_to_packed hFeas hOut
  have hData' (a : ℕ) (ha : a ∈ R.serialize q) :
      (encodeInt R.externalInstance.limbWidth (Int.ofNat a)).length ≤ 3 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hi : R.atRow i ∈ R.arcs := List.getElem_mem i.isLt
    apply smallInt_words
    simpa using ((hOpt.1.1 i).trans (hData.capacity _ hi)).trans_lt R.rows_lt_externalRadix
  have hBound := flatMap_words _ _ 3 hData'
  rw [show (R.serialize q).length = R.arcs.length by simp [serialize]] at hBound
  rw [heq,externalAnswer,List.length_cons]
  omega

end GreedyShortcuts.ChainCoverFlow.PriceInput.Request
