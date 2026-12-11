import OnlineReachabilityPreservers.DegreeReturnRankBands

/-! The two later roles in terminal patterns impose an order even
when the cycle and triangle arise from different patterns. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

section

variable {I V : Type*} [LinearOrder I] [DecidableEq V]

/-- Joining an incoming triangle and an outgoing cycle in their common
later row would form a half-five bridge if the cycle closed before the
triangle's river. This constrains interactions between different patterns. -/
theorem HalfSixTerminalPattern.river_le_cycleEnd_of_shared_lateRow
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {v : V} (cycle triangle : HalfSixTerminalPattern rows v)
    (shared : triangle.triangle.arc 1 = cycle.cycle 0) :
    triangle.triangle.river ≤ cycle.cycle 2 := by
  by_contra! early
  let a := triangle.triangle.vertex 0
  let u := triangle.triangle.vertex 1
  let x := cycle.firstCorner
  let y := cycle.secondCorner
  let A := triangle.triangle.arc 0
  let S := cycle.cycle 0
  let B := cycle.cycle 1
  let C := cycle.cycle 2
  let R := triangle.triangle.river
  have au : Before rows A a u := triangle.triangle.arcStep 0
  have uv : Before rows S u v := by
    have h : Before rows (triangle.triangle.arc 1) u v :=
      Eq.mp (congrArg (Before rows (triangle.triangle.arc 1) u) triangle.terminal) (triangle.triangle.arcStep 1)
    exact Eq.mp (congrArg (fun i => Before rows i u v) shared) h
  have vx : Before rows S v x := cycle.outStep
  have xy : Before rows B x y := cycle.middleStep
  have yv : Before rows C y v := cycle.inStep
  have av : Before rows R a v := triangle.terminal ▸ triangle.triangle.riverStep
  have ux : Before rows S u x := ⟨uv.1, vx.2.1, uv.2.2.trans vx.2.2⟩
  have AS : A ≠ S := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (triangle.triangle.distinctArcs (h.trans shared.symm))
  have BS : B ≠ S := fun h => (by decide : (1 : Fin 3) ≠ 0) (cycle.distinctCycleRows h)
  have CS : C ≠ S := fun h => (by decide : (2 : Fin 3) ≠ 0) (cycle.distinctCycleRows h)
  have RS : R ≠ S := fun h => triangle.triangle.river_ne_arc 1 (h.trans shared.symm)
  have RC : R ≠ C := early.ne'
  have AB : A ≠ B := by
    intro same
    exact listBefore_ne ux (unique AS au.2.1 uv.1 (same.symm ▸ xy.1) vx.2.1)
  have AC : A ≠ C := by
    intro same
    exact listBefore_ne uv (unique AS au.2.1 uv.1 (same.symm ▸ yv.2.1) uv.2.1)
  have RB : R ≠ B := by
    intro same
    exact listBefore_ne vx (unique RS av.2.1 vx.1 (same.symm ▸ xy.1) vx.2.1)
  have RA : R ≠ A := triangle.triangle.river_ne_arc 0
  have BC : B ≠ C := fun h => (by decide : (1 : Fin 3) ≠ 2) (cycle.distinctCycleRows h)
  have ax : a ≠ x := fun eq =>
    listBefore_ne av (unique RS av.1 (eq.symm ▸ vx.2.1) av.2.1 vx.1)
  have ay : a ≠ y := fun eq =>
    listBefore_ne av (unique RC av.1 (eq.symm ▸ yv.1) av.2.1 yv.2.1)
  have uy : u ≠ y := fun eq =>
    listBefore_ne yv (unique CS yv.1 (eq ▸ uv.1) yv.2.1 uv.2.1)
  let vertices : Fin 5 → V := ![a,u,x,y,v]
  let arcs : Fin 4 → I := ![A,S,B,C]
  have verticesInj : Function.Injective vertices := by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp [vertices] at equal ⊢ <;>
      first
      | exact (listBefore_ne au equal).elim
      | exact (ax equal).elim
      | exact (ay equal).elim
      | exact (listBefore_ne av equal).elim
      | exact (listBefore_ne ux equal).elim
      | exact (uy equal).elim
      | exact (listBefore_ne uv equal).elim
      | exact (listBefore_ne xy equal).elim
      | exact (listBefore_ne vx equal.symm).elim
      | exact (listBefore_ne yv equal).elim
      | exact (listBefore_ne au equal.symm).elim
      | exact (ax equal.symm).elim
      | exact (ay equal.symm).elim
      | exact (listBefore_ne av equal.symm).elim
      | exact (listBefore_ne ux equal.symm).elim
      | exact (uy equal.symm).elim
      | exact (listBefore_ne uv equal.symm).elim
      | exact (listBefore_ne xy equal.symm).elim
      | exact (listBefore_ne vx equal).elim
      | exact (listBefore_ne yv equal.symm).elim
  have arcsInj : Function.Injective arcs := by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp [arcs] at equal ⊢ <;>
      first
      | exact (AS equal).elim
      | exact (AB equal).elim
      | exact (AC equal).elim
      | exact (BS equal).elim
      | exact (BC equal).elim
      | exact (CS equal).elim
      | exact (AS equal.symm).elim
      | exact (AB equal.symm).elim
      | exact (AC equal.symm).elim
      | exact (BS equal.symm).elim
      | exact (BC equal.symm).elim
      | exact (CS equal.symm).elim
  have riverDifferent (i : Fin 4) : R ≠ arcs i := by
    fin_cases i
    · exact RA
    · exact RS
    · exact RB
    · exact RC
  let bad : Bridge (Before rows) 3 := by
    refine ⟨vertices, arcs, R, verticesInj, arcsInj, riverDifferent, av, ?_⟩
    intro i
    fin_cases i
    · exact au
    · exact ux
    · exact xy
    · exact yv
  exact free (by decide) bad early

/-- Along a chain in the directed graph of later roles, the rivers
arrive in strictly increasing order. The witnesses may otherwise
come from unrelated patterns. -/
theorem halfSixTerminalPattern_chain_strict_rivers
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {v : V} {n : ℕ} (patterns : Fin (n+1) → HalfSixTerminalPattern rows v)
    (chain : ∀ i : Fin n, (patterns i.castSucc).triangle.arc 1 = (patterns i.succ).cycle 0) :
    StrictMono (fun i => (patterns i).triangle.river) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact ((patterns i.succ).river_le_cycleEnd_of_shared_lateRow free
    (fun {_ _ _ _} => unique) (patterns i.castSucc) (chain i)).trans_lt (patterns i.succ).earlier

/-- The directed graph of later cycle-row to triangle-row dependencies
has no closed walk of positive length. -/
theorem halfSixTerminalPattern_no_closed_late_chain
    {rows : I → List V} (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {v : V} {n : ℕ} (patterns : Fin (n+1) → HalfSixTerminalPattern rows v)
    (chain : ∀ i : Fin n, (patterns i.castSucc).triangle.arc 1 = (patterns i.succ).cycle 0) :
    (patterns (Fin.last n)).triangle.arc 1 ≠ (patterns 0).cycle 0 := by
  intro close
  have ordered := halfSixTerminalPattern_chain_strict_rivers free (fun {_ _ _ _} => unique) patterns chain
  have next := (patterns 0).river_le_cycleEnd_of_shared_lateRow free
    (fun {_ _ _ _} => unique) (patterns (Fin.last n)) close
  exact ((ordered.monotone (Fin.zero_le (Fin.last n))).trans next).not_gt (patterns 0).earlier

end

variable {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]

/-- If every edge in a consecutive dependency chain uses the same older
copy, there are at most one fewer edges than the width of that copy. -/
theorem halfSixTerminalPattern_chain_length_of_common_early_block
    {rows : I → List V}
    (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {v : V} {n width block : ℕ} (widthPos : 0 < width)
    (patterns : Fin (n+1) → HalfSixTerminalPattern rows v)
    (chain : ∀ i : Fin n, (patterns i.castSucc).triangle.arc 1 = (patterns i.succ).cycle 0)
    (live : ∀ i, (patterns i).SurvivesVertexBlocks width)
    (common : ∀ i, listVertexBlockRank rows width (patterns i).triangle.river v = block) :
    n+2 ≤ width := by
  let row : Fin (n+2) → I := Fin.cases ((patterns 0).cycle 2) (fun i => (patterns i).triangle.river)
  have increases : StrictMono row := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (patterns 0).earlier
    · exact halfSixTerminalPattern_chain_strict_rivers free (fun {_ _ _ _} => unique)
        patterns chain Fin.castSucc_lt_succ
  have hasTerminal (i : Fin (n+2)) : v ∈ rows (row i) := by
    refine Fin.cases (patterns 0).inStep.2.1 (fun j => ?_) i
    exact Eq.mp (congrArg (fun x : V => x ∈ rows ((patterns j).triangle.river)) (patterns j).terminal)
      (patterns j).triangle.riverStep.2.1
  let rank (i : Fin (n+2)) := degreeOccurrenceRank rows (row i) v
  have inBlock (i : Fin (n+2)) : rank i / width = block := by
    refine Fin.cases ?_ (fun j => common j) i
    exact ((live 0).2.2.2.2.2.1).trans (common 0)
  let offset (i : Fin (n+2)) : Fin width := ⟨rank i % width, Nat.mod_lt _ widthPos⟩
  rw [← Fintype.card_fin (n+2), ← Fintype.card_fin width]
  apply Fintype.card_le_of_injective offset
  intro i j same
  have count : rank i = rank j := by
    have h := congrArg Fin.val same
    change rank i % width = rank j % width at h
    rw [← Nat.mod_add_div (rank i) width, ← Nat.mod_add_div (rank j) width, inBlock, inBlock, h]
  apply increases.injective
  exact predecessor_count_injective _ (by simpa [occurrences] using hasTerminal i)
    (by simpa [occurrences] using hasTerminal j) count

/-- Every surviving dependency chain stays inside one later copy. When
both later incidences avoid the band, the distinct rows of the chain
fit in just the portion of that copy outside the band. -/
theorem halfSixTerminalPattern_chain_length_in_later_band_complement
    {rows : I → List V}
    (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {v : V} {n width span : ℕ} (widthPos : 0 < width)
    (patterns : Fin (n+1) → HalfSixTerminalPattern rows v)
    (chain : ∀ i : Fin n, (patterns i.castSucc).triangle.arc 1 = (patterns i.succ).cycle 0)
    (live : ∀ i, (patterns i).SurvivesVertexBlocks width)
    (outside : ∀ i, span ≤ degreeOccurrenceRank rows ((patterns i).cycle 0) v % width ∧
      span ≤ degreeOccurrenceRank rows ((patterns i).triangle.arc 1) v % width) :
    n+2 ≤ width-span := by
  let row : Fin (n+2) → I := Fin.cases ((patterns 0).cycle 0) (fun i => (patterns i).triangle.arc 1)
  have fromRow (i : Fin (n+1)) : row i.castSucc = (patterns i).cycle 0 := by
    refine Fin.cases rfl (fun j => ?_) i
    exact chain j
  have toRow (i : Fin (n+1)) : row i.succ = (patterns i).triangle.arc 1 := rfl
  have ordered := halfSixTerminalPattern_chain_strict_rivers free (fun {_ _ _ _} => unique) patterns chain
  have before {i j : Fin (n+2)} (lt : i < j) : row i ≠ row j := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b,rfl⟩
      · exact (Fin.not_lt_zero _ lt).elim
      · rw [fromRow,toRow]
        intro same
        have le : a ≤ b := by
          have h := Fin.lt_def.mp lt
          simp only [Fin.val_castSucc,Fin.val_succ] at h
          exact Fin.le_iff_val_le_val.mpr (by omega)
        have joins := (patterns a).river_le_cycleEnd_of_shared_lateRow free
          (fun {_ _ _ _} => unique) (patterns b) same.symm
        exact (patterns a).earlier.not_ge ((ordered.monotone le).trans joins)
    · exact ((Fin.le_last j).not_gt lt).elim
  have rowInj : Function.Injective row := by
    intro i j same
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (before lt same).elim
    · exact eq
    · exact (before gt same.symm).elim
  let r (i : Fin (n+2)) := degreeOccurrenceRank rows (row i) v
  have eachEdge (i : Fin (n+1)) : r i.castSucc / width = r i.succ / width := by
    change listVertexBlockRank rows width (row i.castSucc) v = listVertexBlockRank rows width (row i.succ) v
    rw [fromRow,toRow]
    exact (live i).2.2.1.symm
  have oneBlock (i : Fin (n+2)) : r i / width = r 0 / width := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i previous => exact (eachEdge i).symm.trans previous
  have eachVisited (i : Fin (n+2)) : v ∈ rows (row i) := by
    refine Fin.cases (patterns 0).outStep.1 (fun j => ?_) i
    exact Eq.mp (congrArg (fun x : V => x ∈ rows ((patterns j).triangle.arc 1)) (patterns j).terminal)
      ((patterns j).triangle.arcStep 1).2.1
  have lo (i : Fin (n+2)) : span ≤ r i % width :=
    Fin.cases (outside 0).1 (fun j => (outside j).2) i
  let offset (i : Fin (n+2)) : Fin (width-span) :=
    ⟨r i % width - span, by have := lo i; have := Nat.mod_lt (r i) widthPos; omega⟩
  rw [← Fintype.card_fin (n+2), ← Fintype.card_fin (width-span)]
  apply Fintype.card_le_of_injective offset
  intro i j same
  have h := congrArg Fin.val same
  change r i % width - span = r j % width - span at h
  have remainder : r i % width = r j % width := by have := lo i; have := lo j; omega
  have ex : r i = r j := by
    rw [← Nat.mod_add_div (r i) width, ← Nat.mod_add_div (r j) width, oneBlock i, oneBlock j, remainder]
  apply rowInj
  exact predecessor_count_injective _ (by simpa [occurrences] using eachVisited i)
    (by simpa [occurrences] using eachVisited j) ex

end OnlineReachabilityPreservers
