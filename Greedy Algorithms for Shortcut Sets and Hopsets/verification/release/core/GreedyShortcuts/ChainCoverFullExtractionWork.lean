import GreedyShortcuts.ChainCoverFlowSweep

/-! Count the remaining stages of the packed extractor in the same
source-level model as `sweepLinearCounted`. -/
namespace GreedyShortcuts.ChainCoverFlow.Buckets

variable {α : Type*}

def Slots.emptyCounted : (h : ℕ) → Slots α h × ℕ
  | 0 => (.nil, 1)
  | h+1 =>
    let p := emptyCounted h
    (.cons none p.1, p.2 + 1)

theorem Slots.emptyCounted_spec (h : ℕ) :
    (emptyCounted (α:=α) h).1 = empty h ∧ (emptyCounted (α:=α) h).2 = h+1 := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h ih => simp only [emptyCounted, empty, ih.1, ih.2, and_self]

def Slots.singleCounted (h : ℕ) (x : α) : Slots α (h+1) × ℕ :=
  match h with
  | 0 => (.cons (some (.leaf x)) .nil, 1)
  | d+1 =>
    let p := singleCounted d x
    (.cons none p.1, p.2 + 1)

theorem Slots.singleCounted_spec (h : ℕ) (x : α) :
    (singleCounted h x).1 = single h x ∧ (singleCounted h x).2 = h+1 := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩
  | succ h ih => simp only [singleCounted, single, ih.1, ih.2, and_self]

/-- The merge has one recursive call for each slot and one at the
terminating pair of empty lists. `mergeDispatches` records that shape. -/
def mergeDispatches {h : ℕ} (left : Slots α h) : ℕ :=
  match left with
  | .nil => 1
  | .cons _ tail => mergeDispatches tail + 1

theorem mergeDispatches_eq {h : ℕ} (left : Slots α h) : mergeDispatches left = h+1 := by
  induction left with
  | nil => rfl
  | cons _ tail ih => simp only [mergeDispatches, ih]

/-- Fold the same identifiers, charging a dispatch for the fold, each
singleton constructor, each merge dispatch and each empty constructor. -/
def Slots.ofListCounted (h : ℕ) : List α → Slots α (h+1) × ℕ
  | [] =>
    let p := emptyCounted (α:=α) (h+1)
    (p.1, p.2+1)
  | x::xs =>
    let old := ofListCounted h xs
    let item := singleCounted h x
    (merge item.1 old.1, old.2+item.2+mergeDispatches item.1+1)

theorem Slots.ofListCounted_spec (h : ℕ) (xs : List α) :
    (ofListCounted h xs).1 = ofList h xs ∧
      (ofListCounted h xs).2 = h+3+(2*h+4)*xs.length := by
  induction xs with
  | nil => simp [ofListCounted, ofList, (emptyCounted_spec (α:=α) (h+1)).1,
      (emptyCounted_spec (α:=α) (h+1)).2, Nat.add_assoc]
  | cons x xs ih =>
    have hs := singleCounted_spec h x
    constructor
    · simp only [ofListCounted, hs.1, ih.1, ofList, List.foldr_cons]
    · simp only [ofListCounted, ih.2, hs.2, mergeDispatches_eq, List.length_cons, Nat.mul_succ]
      omega

end GreedyShortcuts.ChainCoverFlow.Buckets

namespace GreedyShortcuts.ChainCoverFlow.Transport

open Finset Buckets

variable {n k h : ℕ}

/-- Allocate the literal two indexed tables and initialize the source
bucket. Charge one visit per table entry, one per generated identifier,
the empty shared slot list, the bucket fill, and the source update. -/
def State.initialWithWork (source : Fin n) : State n k h × ℕ :=
  let empty := Slots.emptyCounted (α:=Fin k) (h+1)
  let ids := Slots.ofListCounted h (List.finRange k)
  let buckets := (Vector.replicate n empty.1).set source.val ids.1
  let histories := Vector.replicate k []
  (⟨buckets,histories⟩, n+2*k+empty.2+ids.2+3)

theorem State.initialWithWork_spec (source : Fin n) :
    (initialWithWork (k:=k) (h:=h) source).1 = initial source ∧
      (initialWithWork (k:=k) (h:=h) source).2 = n+2*h+8+(2*h+6)*k := by
  have he := Slots.emptyCounted_spec (α:=Fin k) (h+1)
  have hi := Slots.ofListCounted_spec h (List.finRange k)
  constructor
  · simp only [initialWithWork, he.1, hi.1, initial]
    rfl
  · change n+2*k+(Slots.emptyCounted (α:=Fin k) (h+1)).2+
      (Slots.ofListCounted h (List.finRange k)).2+3 = _
    rw [he.2, hi.2, List.length_finRange, show (2*h+6)*k = (2*h+4)*k+2*k by ring]
    omega

/-- The histories have already been reversed by the literal sweep.
Their lengths are also the numbers of entries visited by reversal. -/
def sweepLinearWithWork (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    Option (Vector (List (Fin n)) k × ℕ) :=
  let init := State.initialWithWork (k:=k) (h:=k.log2) source
  (sweepMainCounted outgoing init.1 (List.finRange n)).map fun (state,visits) =>
    let out := Vector.ofFn (fun i => (state.history i).reverse)
    let histories := ((List.finRange k).map (fun i => out[i.val].length)).sum
    (out, init.2+visits+n+k+histories+2)

theorem sweepLinearWithWork_fst (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    (sweepLinearWithWork k source outgoing).map Prod.fst = sweepLinear k source outgoing := by
  rw [← (sweepLinearCounted_spec k source outgoing).1]
  simp only [sweepLinearWithWork, (State.initialWithWork_spec source).1, sweepLinearCounted, Option.map_map]
  rfl

/-- The initial identifier loop, main traversal and final histories
all have explicit bounds when the packed amounts form a legal flow. -/
theorem Plan.sweepLinearWithWork_spec (P : Plan n k) :
    ∃ out visits, sweepLinearWithWork k P.source P.outgoing = some (out,visits) ∧ P.Output out ∧
      visits ≤ (k.log2+15)*n+(2*k.log2+7)*k+
        (5*k.log2+20)*(∑ v : Fin n, P.outgoing[v.val].length)+2*k.log2+11 := by
  obtain ⟨out,hout,hValid⟩ := P.sweepLinear_spec
  rw [← sweepLinearWithWork_fst] at hout
  obtain ⟨⟨actual,work⟩,hRun,hOut⟩ := Option.map_eq_some_iff.mp hout
  change actual = out at hOut
  subst actual
  refine ⟨out,work,hRun,hValid,?_⟩
  simp only [sweepLinearWithWork, (State.initialWithWork_spec P.source).1] at hRun
  obtain ⟨⟨state,mainWork⟩,hMain,hParts⟩ := Option.map_eq_some_iff.mp hRun
  obtain ⟨hLists,hWork⟩ := Prod.mk.inj hParts
  change Vector.ofFn (fun i => (state.history i).reverse) = out at hLists
  change (State.initialWithWork (h:=k.log2) P.source).2 + mainWork + n + k +
    ((List.finRange k).map (fun i => (Vector.ofFn (fun i => (state.history i).reverse))[i.val].length)).sum + 2 =
    work at hWork
  rw [hLists,(State.initialWithWork_spec P.source).2] at hWork
  have hBudget := (sweepLinearCounted_spec k P.source P.outgoing).2 out mainWork (by
    rw [sweepLinearCounted,hMain]
    simp only [Option.map_some,hLists])
  have hFinish := P.output_sum_length_le hValid
  rw [← List.sum_ofFn, List.ofFn_eq_map] at hFinish
  rw [show (k.log2+15)*n = (k.log2+12)*n + 3*n by ring,
    show (2*k.log2+7)*k = (2*k.log2+6)*k+k by ring]
  omega

end GreedyShortcuts.ChainCoverFlow.Transport
