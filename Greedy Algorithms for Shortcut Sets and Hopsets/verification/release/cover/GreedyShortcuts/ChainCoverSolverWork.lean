import GreedyShortcuts.ChainCoverLabelWork
import GreedyShortcuts.ChainCoverSolverResources

/-! The two external calls in the literal wrapper, counted under a supplied
solver work bound. The preparation counter is reported separately. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput

structure CoverWork where
  dictionaryDispatches : ℕ
  solverCalls : ℕ
  solverWork : ℕ
  deriving Repr

/-- Run the same cover construction with a solver whose answer carries
its work in the solver's own cost model. Failed calls still incur work. -/
def coverWithMeasuredSolver (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (records : List (ℕ × ℕ)) (ell : ℕ) : Option DecodedCover × CoverWork :=
  let prepared := prepareDictionaryCounted records
  let finish := fun out calls work => (out,⟨prepared.2,calls,work⟩)
  match prepared.1 with
  | none => finish none 0 0
  | some p =>
    if p.labels.size = 0 then finish (coverFromFlows p ell [] []) 0 0
    else
      let first := solve (preparedSplitRequest p ell)
      match first.1 with
      | none => finish none 1 first.2
      | some amounts =>
        let second := solve (preparedPriceRequest p ell amounts)
        finish (second.1.bind fun values => coverFromFlows p ell amounts values)
          2 (first.2+second.2)

theorem coverWithMeasuredSolver_fst (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (records : List (ℕ × ℕ)) (ell : ℕ) :
    (coverWithMeasuredSolver solve records ell).1 = coverWithSolver (fun q => (solve q).1) records ell := by
  unfold coverWithMeasuredSolver coverWithSolver
  dsimp only
  rw [prepareDictionaryCounted_fst]
  cases prepare records with
  | none => rfl
  | some p =>
    dsimp only
    change _ = if p.labels.size = 0 then coverFromFlows p ell [] [] else
        (solve (preparedSplitRequest p ell)).1.bind fun first =>
          (solve (preparedPriceRequest p ell first)).1.bind fun second => coverFromFlows p ell first second
    by_cases h : p.labels.size = 0
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
      cases (solve (preparedSplitRequest p ell)).1 <;> rfl

/-- The split request has polynomially bounded integer data in its own
number of rows, with a linear bound even when the original input is tiny. -/
theorem splitRequest_dataBound_rows (p : Prepared) (ell : ℕ) :
    let q := preparedSplitRequest p ell
    4*p.labels.size+2 ≤ q.arcs.length+1 ∧ q.DataBound (q.arcs.length+1) 1 := by
  dsimp only
  have hDim : 4*p.labels.size+2 ≤ (preparedSplitRequest p ell).arcs.length+1 := by
    rw [preparedSplitRequest_length]
    omega
  obtain ⟨hcap,hcost,hsupply⟩ := preparedSplitRequest_dataBound p ell
  exact ⟨hDim,⟨fun a ha => (hcap a ha).trans hDim,hcost,fun v => (hsupply v).trans hDim⟩⟩

/-- The artificial-source rows alone cover all old vertices. This lower
bound checks the data range relative to the second request itself. -/
theorem priceRequest_dataBound_rows (p : Prepared) (ell : ℕ) (first : List ℕ) :
    let q := preparedPriceRequest p ell first
    4*p.labels.size+3 ≤ q.arcs.length+1 ∧ q.DataBound (q.arcs.length+1) 1 := by
  dsimp only
  have hDim : 4*p.labels.size+3 ≤ (preparedPriceRequest p ell first).arcs.length+1 := by
    simp only [preparedPriceRequest,auxiliaryArcs_length]
    omega
  obtain ⟨hcap,hcost,hsupply⟩ := preparedPriceRequest_dataBound p ell first
  have hBound : 4*p.labels.size+2 ≤ (preparedPriceRequest p ell first).arcs.length+1 := by omega
  exact ⟨hDim,⟨fun a ha => (hcap a ha).trans hBound,hcost,fun v => (hsupply v).trans hBound⟩⟩

/-- A monotone solver work bound for requests with linear integral data
transfers to the two literal calls. This includes zero and one-call runs. -/
theorem coverWithMeasuredSolver_budget (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (W : ℕ → ℕ) (hW : Monotone W)
    (hSolve : ∀ {n} (q : Request n), n ≤ q.arcs.length+1 → q.DataBound (q.arcs.length+1) 1 →
      (solve q).2 ≤ W q.arcs.length) (records : List (ℕ × ℕ)) (ell : ℕ) :
    let work := (coverWithMeasuredSolver solve records ell).2
    let m := (strictRecords records).length
    work.dictionaryDispatches ≤ 14*records.length*(3*Nat.log2 (2*records.length+1)+3) ∧
      work.solverCalls ≤ 2 ∧ work.solverWork ≤ W (13*m+1)+W (34*m+4) := by
  let m := (strictRecords records).length
  have hd := prepareDictionaryCounted_budget records
  unfold coverWithMeasuredSolver
  dsimp only
  rw [prepareDictionaryCounted_fst]
  cases hp : prepare records with
  | none => exact ⟨hd,Nat.zero_le _,Nat.zero_le _⟩
  | some p =>
    dsimp only
    have hMatch := prepare_sound hp
    by_cases hEmpty : p.labels.size = 0
    · rw [ite_eq_left hEmpty]
      exact ⟨hd,Nat.zero_le _,Nat.zero_le _⟩
    · rw [ite_eq_right hEmpty]
      have hFirst := splitRequest_dataBound_rows p ell
      have hrow1 : (preparedSplitRequest p ell).arcs.length ≤ 13*m+1 :=
        (preparedRequests_resource_bounds hMatch ell []).2.1
      have hWork1 := (hSolve _ hFirst.1 hFirst.2).trans (hW hrow1)
      cases hs : (solve (preparedSplitRequest p ell)).1 with
      | none => exact ⟨hd,Nat.le_succ 1,hWork1.trans (Nat.le_add_right _ _)⟩
      | some first =>
        have hSecond := priceRequest_dataBound_rows p ell first
        have hrow2 : (preparedPriceRequest p ell first).arcs.length ≤ 34*m+4 :=
          (preparedRequests_resource_bounds hMatch ell first).2.2.1
        have hWork2 := (hSolve _ hSecond.1 hSecond.2).trans (hW hrow2)
        exact ⟨hd,Nat.le_refl 2,Nat.add_le_add hWork1 hWork2⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
