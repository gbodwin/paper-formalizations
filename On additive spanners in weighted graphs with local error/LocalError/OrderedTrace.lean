import LocalError.OrderedRun

namespace LocalError.Finish
open SimpleGraph Finset Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {vs : List V} {n : ℕ}

/-- Record the current spanner and destination before each restricted search. -/
def logSteps (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (D : V × V → Job V) (c : ℚ) :
    ℕ → Finset (V × V) → Edges V → Result V × List (Edges V × V)
  | 0,_,K => (⟨K,0,0,0,0⟩,[])
  | j+1,P,K =>
    let l := active vs P
    match chooseMin (fun z => priority (D z)) l with
    | none => (⟨K,0,l.length,0,0⟩,[])
    | some z =>
      let a := D z
      let T := DP.table G vs w K z.2 0
      let ok := match DP.fetch (z.1,0) T.rows with
        | none => false
        | some p => decide (price w p ≤ a.len+c*a.peak)
      let J := if ok then K else K ∪ a.middle
      let b := logSteps G vs w D c j (P.erase z) J
      (⟨b.1.edges,T.slots+b.1.slots,l.length+b.1.select,1+b.1.visits,(if ok then 0 else 1)+b.1.adds⟩,
        (K,z.2)::b.2)

theorem erase_steps (w : Sym2 V → ℚ) (D : V × V → Job V) (c : ℚ) (j : ℕ)
    (P : Finset (V × V)) (K : Edges V) :
    let b := logSteps G vs w D c j P K
    b.1 = dispatch G vs w D c j P K ∧ b.2.length = b.1.visits := by
  induction j generalizing P K with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [logSteps,dispatch]
    dsimp only
    cases e : chooseMin (fun z => priority (D z)) (active vs P) with
    | none => exact ⟨rfl,rfl⟩
    | some z =>
      dsimp only
      obtain ⟨eq,hl⟩ := ih (P.erase z) (visit G vs w c K z (D z))

      let f := fun b : Result V => Result.mk b.edges ((DP.table G vs w K z.2 0).slots+b.slots)
        ((active vs P).length+b.select) (1+b.visits)
        ((if fits G vs w K z ((D z).len+c*(D z).peak) then 0 else 1)+b.adds)
      refine ⟨congrArg f eq,?_⟩
      rw [List.length_cons,Nat.add_comm _ 1]
      exact congrArg (1+·) hl

structure History (V : Type) where
  result : Report V
  first : List V
  later : List (Edges V × V)

def logged (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (six : Bool) (ε : ℚ) : History V :=
  if P = ∅ then ⟨⟨⟨∅,0,0,0,0⟩,0⟩,[],[]⟩ else
  let d := root (power six) P.card
  let h := start G vs w d vs
  let A := rows G vs w h.1 (width six (Fintype.card V) d) P
  let D := read A
  let I := h.1 ∪ P.biUnion (fun z => (D z).paid)
  let b := logSteps G vs w D (base six + ε) P.card P I
  let slots := (A.map (fun (x : (V × V) × Job V × ℕ) => x.2.2)).sum + b.1.slots
  ⟨⟨{b.1 with slots := slots},h.2⟩,A.map (fun x => x.1.2),b.2⟩

theorem logged_spec (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (six : Bool) (ε : ℚ) :
    let b := logged G vs w P six ε
    b.result = compute G vs w P six ε ∧ b.first.length = P.card ∧
    b.later.length = b.result.output.visits := by
  by_cases hz : P = ∅
  · subst P
    simp [logged,compute]
  let d := root (power six) P.card
  let h := start G vs w d vs
  let A := rows G vs w h.1 (width six (Fintype.card V) d) P
  let D := read A
  let I := h.1 ∪ P.biUnion (fun z => (D z).paid)
  obtain ⟨eq,hl⟩ := erase_steps (G := G) (vs := vs) w D (base six+ε) P.card P I
  simp only [logged,compute,hz,↓reduceIte,assemble,List.length_map]
  refine ⟨?_,by rw [rows,List.length_map,active_length hv hd],hl⟩
  unfold I D A h d at eq
  rw [eq]

theorem actual (L : Table n) (P : Finset (Fin n × Fin n)) (six : Bool) (ε : ℚ)
    (h : clean L = true) (he : 0 < ε) :
    let b := logged (graph L) (List.finRange n) (weight L) P six ε
    let a := bill (graph L) (List.finRange n) (weight L) b.first b.later
    Finish.run L P six ε = some b.result ∧
    b.first.length = P.card ∧ b.later.length = P.card ∧
    a.tests ≤ 2*P.card*((n-1)*(n*n)) ∧ a.terms ≤ 2*(n-1)*a.tests := by
  obtain ⟨o,hr,_,_,_,hc,_,_,hb⟩ := Finish.run_spec L P six ε h he
  obtain ⟨eq,ha,hl⟩ := logged_spec (G := graph L) List.mem_finRange
    (List.nodup_finRange n) (weight L) P six ε
  rw [Finish.run,ite_eq_left (by simp [h,he])] at hr
  rw [Option.some.inj hr] at eq
  rw [eq] at hl
  obtain ⟨h1,h2⟩ := hb _ _ ha hl
  rw [hc.2.2.2] at h1
  exact ⟨by rw [eq,Finish.run,ite_eq_left (by simp [h,he]),hr],ha,hl.trans hc.1,
    by simpa [DP.scans] using h1,h2⟩

end LocalError.Finish
