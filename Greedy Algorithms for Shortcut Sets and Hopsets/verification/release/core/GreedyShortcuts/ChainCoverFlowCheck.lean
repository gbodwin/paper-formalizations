import GreedyShortcuts.ChainCoverFlowDual
import GreedyShortcuts.ChainCoverSplitArcs

/-! A verifier for raw arc amounts and vertex prices on the sparse split
network. Balances are accumulated in an indexed table. The dense amount
function is used only in the correctness theorem. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseCertificate

open Finset

variable {V : Type*} [DecidableEq V]

structure Row (V : Type*) where
  arc : Arc V
  amount : ℕ

private def endpoints (r : Row V) : Vertex V × Vertex V := (r.arc.tail,r.arc.head)

private def read {n : ℕ} (values : Vector ℤ n) (i : Fin n) : ℤ := values[i.val]

private def addAt {n : ℕ} (v : Vector ℤ n) (i : Fin n) (a : ℤ) : Vector ℤ n :=
  v.set i.val (read v i + a)

private theorem read_addAt {n : ℕ} (v : Vector ℤ n) (i j : Fin n) (a : ℤ) :
    read (addAt v i a) j = read v j + (if i=j then a else 0) := by
  by_cases hij : i=j
  · subst j
    simp [read,addAt]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [read,addAt,hij,hne]

private def addRow {n : ℕ} (index : Vertex V → Fin n) (v : Vector ℤ n) (r : Row V) : Vector ℤ n :=
  let w := addAt v (index r.arc.tail) r.amount
  addAt w (index r.arc.head) (-(r.amount : ℤ))

private def contribution (r : Row V) (x : Vertex V) : ℤ :=
  (if r.arc.tail=x then (r.amount : ℤ) else 0) - (if r.arc.head=x then (r.amount : ℤ) else 0)

private theorem read_addRow {n : ℕ} (index : Vertex V → Fin n) (hi : Function.Injective index)
    (v : Vector ℤ n) (r : Row V) (x : Vertex V) :
    read (addRow index v r) (index x) = read v (index x) + contribution r x := by
  simp only [addRow,read_addAt,hi.eq_iff,contribution]
  by_cases h : r.arc.head=x <;> simp [h,sub_eq_add_neg,add_assoc]

private theorem balance_fold {n : ℕ} (index : Vertex V → Fin n) (hi : Function.Injective index)
    (rows : List (Row V)) (v : Vector ℤ n) (x : Vertex V) :
    read (rows.foldl (addRow index) v) (index x) =
      read v (index x) + (rows.map (fun r => contribution r x)).sum := by
  induction rows generalizing v with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,read_addRow index hi,add_assoc]

private def rowOK {n : ℕ} (index : Vertex V → Fin n) (price : Vector ℤ n) (r : Row V) : Bool :=
  let c := r.arc.price + read price (index r.arc.tail) - read price (index r.arc.head)
  decide (r.amount ≤ r.arc.limit ∧ (r.amount < r.arc.limit → 0 ≤ c) ∧
    (0 < r.amount → c ≤ 0))

private def demandAt {n : ℕ} (index : Vertex V → Fin n) (value : ℕ) (i : Fin n) : ℤ :=
  (if i=index Vertex.source then (value : ℤ) else 0) - (if i=index Vertex.sink then (value : ℤ) else 0)

/-- The signed table after all the given rows have been processed. -/
def balanceTable {n : ℕ} (index : Vertex V → Fin n) (rows : List (Row V)) : Vector ℤ n :=
  rows.foldl (addRow index) (Vector.replicate n 0)

omit [DecidableEq V] in
/-- Bound the intermediate sum and the final reduced cost of a row check. -/
theorem row_reduced_cost_range {n : ℕ} (index : Vertex V → Fin n) (prices : Vector ℤ n)
    (arc : Arc V) (B : ℕ) (hCost : arc.price.natAbs ≤ 1)
    (hPrices : ∀ i : Fin n, (prices[i.val]).natAbs ≤ B) :
    let intermediate := arc.price + read prices (index arc.tail)
    intermediate.natAbs ≤ B+1 ∧ (intermediate-read prices (index arc.head)).natAbs ≤ 2*B+1 := by
  have hPartial := (Int.natAbs_add_le arc.price (read prices (index arc.tail))).trans
    (Nat.add_le_add hCost (hPrices (index arc.tail)))
  refine ⟨by omega,?_⟩
  have h := Int.natAbs_add_le (arc.price+read prices (index arc.tail)) (-read prices (index arc.head))
  rw [Int.natAbs_neg] at h
  have hHead : (read prices (index arc.head)).natAbs ≤ B := hPrices (index arc.head)
  simp only [sub_eq_add_neg]
  omega

def check {n : ℕ} (index : Vertex V → Fin n) (value : ℕ) (price : Vector ℤ n) (rows : List (Row V)) : Bool :=
  let balances := balanceTable index rows
  rows.all (rowOK index price) &&
    (List.finRange n).all (fun i => decide (read balances i = demandAt index value i))

/-- Generate the network locally and read the submitted amounts in its
specified arc order. The length check prevents a truncated certificate. -/
def checkSplit {n : ℕ} (index : Vertex V → Fin n) (cap value : ℕ) (price : Vector ℤ n)
    (vertices : List V) (edges : List (V × V)) (values : List ℕ) : Bool :=
  let network := arcs cap vertices edges
  decide (network.length=values.length) &&
    check index value price (network.zipWith Row.mk values)

def amount (rows : List (Row V)) (x y : Vertex V) : ℕ :=
  (rows.map (fun r => if endpoints r=(x,y) then r.amount else 0)).sum

private theorem amount_missing (rows : List (Row V)) (x y : Vertex V)
    (h : (x,y) ∉ rows.map endpoints) : amount rows x y = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have h₁ : endpoints r ≠ (x,y) := fun he => h (by simp [he])
    have h₂ : (x,y) ∉ rs.map endpoints := fun hm => h (by simp [hm])
    simp [amount,h₁,show (rs.map (fun a => if endpoints a=(x,y) then a.amount else 0)).sum=0 from ih h₂]

private theorem amount_present (rows : List (Row V)) (r : Row V)
    (hm : r ∈ rows) (hn : (rows.map endpoints).Nodup) : amount rows r.arc.tail r.arc.head = r.amount := by
  induction rows with
  | nil => simp at hm
  | cons q qs ih =>
    obtain ⟨hno,hnt⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | he
    · subst q
      have ht := amount_missing qs r.arc.tail r.arc.head hno
      change (if endpoints r=(r.arc.tail,r.arc.head) then r.amount else 0) +
        amount qs r.arc.tail r.arc.head = r.amount
      rw [ite_eq_left (show endpoints r=(r.arc.tail,r.arc.head) from rfl),ht,add_zero]
    · have hne : endpoints q ≠ endpoints r := by
        intro heq
        exact hno (List.mem_map.mpr ⟨r,he,heq.symm⟩)
      have ht := ih he hnt
      change endpoints q ≠ (r.arc.tail,r.arc.head) at hne
      simp [amount,hne,show
        (qs.map (fun a => if endpoints a=(r.arc.tail,r.arc.head) then a.amount else 0)).sum=r.amount from ht]

variable [Fintype V]

private theorem amount_outgoing (rows : List (Row V)) (x : Vertex V) :
    (∑ y, amount rows x y) =
      (rows.map (fun r => if r.arc.tail=x then r.amount else 0)).sum := by
  classical
  induction rows with
  | nil => simp [amount]
  | cons r rs ih =>
    have he : (∑ y : Vertex V, if endpoints r=(x,y) then r.amount else 0) =
        if r.arc.tail=x then r.amount else 0 := by
      by_cases hx : r.arc.tail=x <;> simp [endpoints,hx]
    simp only [List.map_cons,List.sum_cons,amount,Finset.sum_add_distrib,he] at ih ⊢
    simp only [ih]

private theorem amount_incoming (rows : List (Row V)) (x : Vertex V) :
    (∑ y, amount rows y x) =
      (rows.map (fun r => if r.arc.head=x then r.amount else 0)).sum := by
  classical
  induction rows with
  | nil => simp [amount]
  | cons r rs ih =>
    have he : (∑ y : Vertex V, if endpoints r=(y,x) then r.amount else 0) =
        if r.arc.head=x then r.amount else 0 := by
      by_cases hx : r.arc.head=x <;> simp [endpoints,hx]
    simp only [List.map_cons,List.sum_cons,amount,Finset.sum_add_distrib,he] at ih ⊢
    simp only [ih]

private theorem contribution_sum (rows : List (Row V)) (x : Vertex V) :
    (rows.map (fun r => contribution r x)).sum =
      ((∑ y, amount rows x y : ℕ) : ℤ) - ((∑ y, amount rows y x : ℕ) : ℤ) := by
  rw [amount_outgoing,amount_incoming]
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [contribution] at ih
    simp only [List.map_cons,List.sum_cons,contribution,Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
    omega

private theorem balanceTable_read {n : ℕ} (index : Vertex V → Fin n)
    (hIndex : Function.Injective index) (rows : List (Row V)) (x : Vertex V) :
    read (balanceTable index rows) (index x) =
      ((∑ y, amount rows x y : ℕ) : ℤ) - ((∑ y, amount rows y x : ℕ) : ℤ) := by
  rw [balanceTable,balance_fold index hIndex,contribution_sum]
  simp [read]

private theorem sumMap_take_le {α : Type*} (f : α → ℕ) (rows : List α) (k : ℕ) :
    ((rows.take k).map f).sum ≤ (rows.map f).sum := by
  have h := congrArg (fun l : List α => (l.map f).sum) (List.take_append_drop k rows)
  simp only [List.map_append,List.sum_append] at h
  omega

/-- The balance fold stays between the total incoming and outgoing amounts
in magnitude. This also holds between the two updates of a processed row. -/
theorem balanceTable_prefix_range {n : ℕ} (index : Vertex V → Fin n)
    (hIndex : Function.Injective index) (rows : List (Row V)) (bound : ℕ) (x : Vertex V)
    (hOut : (∑ y, amount rows x y) ≤ bound) (hIn : (∑ y, amount rows y x) ≤ bound)
    (k : ℕ) :
    let w := read (balanceTable index (rows.take k)) (index x)
    (-(bound : ℤ) ≤ w ∧ w ≤ bound) ∧
      ∀ h : k < rows.length,
        let r := rows[k]
        let z := w + (if r.arc.tail = x then (r.amount : ℤ) else 0)
        (-(bound : ℤ) ≤ z ∧ z ≤ bound) := by
  let outgoing := fun r : Row V => if r.arc.tail = x then r.amount else 0
  let incoming := fun r : Row V => if r.arc.head = x then r.amount else 0
  have hOutPrefix (j : ℕ) : ((rows.take j).map outgoing).sum ≤ bound :=
    (sumMap_take_le outgoing rows j).trans (by simpa only [amount_outgoing] using hOut)
  have hInPrefix (j : ℕ) : ((rows.take j).map incoming).sum ≤ bound :=
    (sumMap_take_le incoming rows j).trans (by simpa only [amount_incoming] using hIn)
  have hValue : read (balanceTable index (rows.take k)) (index x) =
      (((rows.take k).map outgoing).sum : ℤ) - (((rows.take k).map incoming).sum : ℤ) := by
    rw [balanceTable_read index hIndex,amount_outgoing,amount_incoming]
  dsimp only
  rw [hValue]
  refine ⟨?_,?_⟩
  · have hout := hOutPrefix k
    have hin := hInPrefix k
    omega
  · intro h
    have hout := hOutPrefix (k+1)
    rw [List.take_succ_eq_append_getElem h,List.map_append,List.sum_append] at hout
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hout
    have hin := hInPrefix k
    have hCast : (outgoing rows[k] : ℤ) =
        if rows[k].arc.tail = x then (rows[k].amount : ℤ) else 0 := by simp [outgoing]
    rw [← hCast]
    omega

/-- A complete row for every generated arc, a successful sparse balance
check, and valid reduced costs certify an optimum at the submitted value. -/
theorem check_sound {G : V → V → Prop} {n : ℕ} (index : Vertex V → Fin n)
    (hi : Function.Injective index) (cap value : ℕ) (price : Vector ℤ n)
    (vertices : List V) (edges : List (V × V))
    (hvertices : vertices.Nodup) (hedges : edges.Nodup)
    (hv : ∀ v, v ∈ vertices)
    (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (rows : List (Row V)) (hrows : rows.map Row.arc = arcs cap vertices edges)
    (hc : check index value price rows = true) :
    ∃ f : Flow G cap value, f.amount = amount rows ∧ f.IsMinCost := by
  classical
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨hrowCheck,hbalances⟩ := hc
  have hnodup : (rows.map endpoints).Nodup := by
    have h := arcs_endpoints_nodup cap vertices edges hvertices hedges
    rw [← hrows,List.map_map] at h
    exact h
  have row_spec (r : Row V) (hr : r ∈ rows) :=
    (arcs_spec G cap vertices edges hv he r.arc).mp
      (hrows ▸ List.mem_map.mpr ⟨r,hr,rfl⟩)
  have row_check (r : Row V) (hr : r ∈ rows) :=
    of_decide_eq_true (List.all_eq_true.mp hrowCheck r hr)
  have find_row (x y : Vertex V) (hxy : edge G x y) :
      ∃ r ∈ rows, r.arc.tail=x ∧ r.arc.head=y := by
    let arc := toArc cap (x,y)
    have hh := (arcs_spec G cap vertices edges hv he arc).mpr ⟨hxy,arc_spec G cap hxy⟩
    obtain ⟨r,hr,hrArc⟩ := List.mem_map.mp (hrows.symm ▸ hh)
    exact ⟨r,hr,congrArg Arc.tail hrArc,congrArg Arc.head hrArc⟩
  have zero_off_edges {x y : Vertex V} (hn : ¬ edge G x y) : amount rows x y = 0 := by
    apply amount_missing
    intro hm
    obtain ⟨r,hr,hrPair⟩ := List.mem_map.mp hm
    have hx := congrArg Prod.fst hrPair
    have hy := congrArg Prod.snd hrPair
    change r.arc.tail=x at hx
    change r.arc.head=y at hy
    exact hn (hx ▸ hy ▸ (row_spec r hr).1)
  let f : Flow G cap value := {
    amount := amount rows
    bounded := by
      intro x y
      by_cases hxy : edge G x y
      · obtain ⟨r,hr,hx,hy⟩ := find_row x y hxy
        subst x
        subst y
        rw [amount_present rows r hr hnodup,←(row_spec r hr).2.1]
        exact (row_check r hr).1
      · rw [zero_off_edges hxy]
        exact Nat.zero_le _
    balance := by
      intro x
      have hh := of_decide_eq_true (List.all_eq_true.mp hbalances (index x) (List.mem_finRange _))
      rw [balanceTable_read index hi] at hh
      simp only [demandAt,hi.eq_iff] at hh
      have hb : ((∑ y, amount rows x y : ℕ) : ℤ) + (if x=Vertex.sink then value else 0 : ℕ) =
          ((∑ y, amount rows y x : ℕ) : ℤ) + (if x=Vertex.source then value else 0 : ℕ) := by
        simp only [Nat.cast_ite,Nat.cast_zero]
        linarith only [hh]
      exact_mod_cast hb
  }
  refine ⟨f,rfl,f.minCost_of_prices (fun x => read price (index x)) ?_⟩
  intro x y
  by_cases hxy : edge G x y
  · obtain ⟨r,hr,hx,hy⟩ := find_row x y hxy
    subst x
    subst y
    have hnew := (row_check r hr).2
    simp only [Flow.reducedCost, f,amount_present rows r hr hnodup,
      ←(row_spec r hr).2.1,←(row_spec r hr).2.2]
    exact hnew
  · have hcap : capacity G cap x y=0 := by simp [capacity,hxy]
    simp [f,zero_off_edges hxy,hcap]

omit [DecidableEq V] [Fintype V] in
private theorem map_arc_zipWith (network : List (Arc V)) (values : List ℕ)
    (hlen : network.length=values.length) :
    (network.zipWith Row.mk values).map Row.arc = network := by
  induction network generalizing values with
  | nil => rfl
  | cons r rs ih =>
    cases values with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      simp only [List.zipWith,List.map_cons,ih as hlen]

theorem checkSplit_sound {G : V → V → Prop} {n : ℕ} (index : Vertex V → Fin n)
    (hi : Function.Injective index) (cap value : ℕ) (price : Vector ℤ n)
    (vertices : List V) (edges : List (V × V))
    (hvertices : vertices.Nodup) (hedges : edges.Nodup)
    (hv : ∀ v, v ∈ vertices)
    (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (values : List ℕ) (hc : checkSplit index cap value price vertices edges values = true) :
    ∃ f : Flow G cap value, f.amount = amount ((arcs cap vertices edges).zipWith Row.mk values) ∧
      f.IsMinCost := by
  simp only [checkSplit,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact check_sound index hi cap value price vertices edges hvertices hedges hv he _
    (map_arc_zipWith _ _ hc.1) hc.2

/-- Exact serialized arc amounts reconstruct the entire flow matrix,
including the zero amounts on nonedges. -/
theorem amount_map_arcs {G : V → V → Prop} {cap value : ℕ} (f : Flow G cap value)
    (vertices : List V) (edges : List (V × V)) (hvertices : vertices.Nodup) (hedges : edges.Nodup)
    (hv : ∀ v, v ∈ vertices) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    amount ((arcs cap vertices edges).map (fun a => Row.mk a (f.amount a.tail a.head))) = f.amount := by
  classical
  let network := arcs cap vertices edges
  let make (a : Arc V) : Row V := ⟨a,f.amount a.tail a.head⟩
  let rows := network.map make
  have harcs : rows.map Row.arc = network := by
    simp [rows,make,List.map_map,Function.comp_def]
  have hnd : (rows.map endpoints).Nodup := by
    have hh := arcs_endpoints_nodup cap vertices edges hvertices hedges
    change (network.map (fun a => (a.tail,a.head))).Nodup at hh
    rw [← harcs,List.map_map] at hh
    exact hh
  change amount rows = f.amount
  funext x y
  by_cases hxy : edge G x y
  · let a := toArc cap (x,y)
    have ha := (arcs_spec G cap vertices edges hv he a).mpr ⟨hxy,arc_spec G cap hxy⟩
    have hm : make a ∈ rows := List.mem_map.mpr ⟨a,ha,rfl⟩
    exact amount_present rows (make a) hm hnd
  · rw [f.amount_eq_zero hxy]
    apply amount_missing
    intro hm
    obtain ⟨r,hr,hrp⟩ := List.mem_map.mp hm
    have ha : r.arc ∈ network := harcs ▸ List.mem_map.mpr ⟨r,hr,rfl⟩
    have hh := (arcs_spec G cap vertices edges hv he r.arc).mp ha
    have hx : r.arc.tail=x := congrArg Prod.fst hrp
    have hy : r.arc.head=y := congrArg Prod.snd hrp
    exact hxy (hx ▸ hy ▸ hh.1)

theorem checkSplit_complete {G : V → V → Prop} {n cap value : ℕ} (f : Flow G cap value)
    (index : Vertex V → Fin n) (hi : Function.Bijective index) (price : Vector ℤ n)
    (hp : f.PriceCertificate (fun x => read price (index x)))
    (vertices : List V) (edges : List (V × V)) (hvertices : vertices.Nodup) (hedges : edges.Nodup)
    (hv : ∀ v, v ∈ vertices) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    checkSplit index cap value price vertices edges
      ((arcs cap vertices edges).map (fun a => f.amount a.tail a.head)) = true := by
  classical
  let network := arcs cap vertices edges
  let make (a : Arc V) : Row V := ⟨a,f.amount a.tail a.head⟩
  let rows := network.map make
  have hzip (as : List (Arc V)) :
      as.zipWith Row.mk (as.map (fun a => f.amount a.tail a.head)) = as.map make := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [ih,make]
  have hamount : amount rows = f.amount := amount_map_arcs f vertices edges hvertices hedges hv he
  simp only [checkSplit,show arcs cap vertices edges = network from rfl,List.length_map,decide_true,
    Bool.true_and,hzip,show network.map make = rows from rfl,check,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,hlim,hcost⟩ := (arcs_spec G cap vertices edges hv he a).mp ha
    simpa only [rowOK,make,decide_eq_true_eq,hlim,hcost,Flow.reducedCost] using
      And.intro (f.bounded a.tail a.head) (hp a.tail a.head)
  · intro i _
    obtain ⟨x,rfl⟩ := hi.2 i
    rw [decide_eq_true_eq,balanceTable_read index hi.1]
    simp only [hamount,demandAt,hi.1.eq_iff,Nat.cast_sum]
    have hb := f.balance x
    zify at hb
    linarith only [hb]

/-- A certificate on a compact, strictly directed edge-list input. -/
def checkPacked {n : ℕ} (cap value : ℕ) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ) : Bool :=
  checkSplit (compactIndex n) cap value price (List.finRange n) edges values

theorem checkPacked_sound {n cap value : ℕ} {G : Fin n → Fin n → Prop}
    (price : Vector ℤ (4*n+2)) (edges : List (Fin n × Fin n)) (values : List ℕ)
    (hedges : edges.Nodup) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (hc : checkPacked cap value price edges values = true) :
    ∃ f : Flow G cap value,
      f.amount = amount ((arcs cap (List.finRange n) edges).zipWith Row.mk values) ∧ f.IsMinCost :=
  checkSplit_sound (compactIndex n) (compactIndex_injective n) cap value price _ edges
    (List.nodup_finRange n) hedges (fun _ => List.mem_finRange _) he values hc

/-- A mathematical price function serialized in the packed vertex order. -/
noncomputable def packedPrices {n : ℕ} (price : Vertex (Fin n) → ℤ) : Vector ℤ (4*n+2) :=
  Vector.ofFn (fun i => price ((Equiv.ofBijective _ (compactIndex_bijective n)).symm i))

theorem read_packedPrices {n : ℕ} (price : Vertex (Fin n) → ℤ) (i : Fin (4*n+2)) :
    (packedPrices price)[i.val] = price ((Equiv.ofBijective _ (compactIndex_bijective n)).symm i) := by
  simp [packedPrices]

theorem checkPacked_complete {n cap value : ℕ} {G : Fin n → Fin n → Prop}
    (f : Flow G cap value) (price : Vertex (Fin n) → ℤ) (hp : f.PriceCertificate price)
    (edges : List (Fin n × Fin n)) (hedges : edges.Nodup) (he : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    checkPacked cap value (packedPrices price) edges
      ((arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)) = true := by
  have heq (x : Vertex (Fin n)) : read (packedPrices price) (compactIndex n x) = price x := by
    unfold read
    rw [read_packedPrices]
    exact congrArg price ((Equiv.ofBijective _ (compactIndex_bijective n)).symm_apply_apply x)
  exact checkSplit_complete f (compactIndex n) (compactIndex_bijective n) _
    ((funext heq).symm ▸ hp) _ edges (List.nodup_finRange n) hedges (fun _ => List.mem_finRange _) he

/-! Count the literal certificate verifier's balance fold and its two
Boolean scans. The model charges one visit per dispatch and one slot
per indexed table entry or generated packed index. -/

private def allWithVisits {α : Type*} (test : α → Bool) : List α → Bool × ℕ
  | [] => (true,1)
  | x::xs =>
    if test x then
      let rest := allWithVisits test xs
      (rest.1,rest.2+1)
    else (false,1)

private theorem allWithVisits_spec {α : Type*} (test : α → Bool) (xs : List α) :
    (allWithVisits test xs).1 = xs.all test ∧ (allWithVisits test xs).2 ≤ xs.length+1 := by
  induction xs with
  | nil => simp [allWithVisits]
  | cons x xs ih =>
    cases ht : test x with
    | false => simp [allWithVisits,ht]
    | true =>
      simp only [allWithVisits,ht,ite_true,List.all_cons,Bool.true_and,List.length_cons,ih.1,true_and]
      omega

private def foldWithVisits {α β : Type*} (step : β → α → β) (initial : β) (xs : List α) : β × ℕ :=
  xs.foldl (fun (value,visits) x => (step value x,visits+1)) (initial,1)

private theorem foldWithVisits_spec {α β : Type*} (step : β → α → β) (initial : β) (xs : List α) :
    (foldWithVisits step initial xs).1 = xs.foldl step initial ∧
      (foldWithVisits step initial xs).2 = xs.length+1 := by
  let f := fun (state : β × ℕ) x => (step state.1 x,state.2+1)
  have hFold (state : β × ℕ) : (xs.foldl f state).1 = xs.foldl step state.1 ∧
      (xs.foldl f state).2 = state.2+xs.length := by
    induction xs generalizing state with
    | nil => simp
    | cons x rest ih =>
      have h := ih (f state x)
      simp only [List.foldl_cons,List.length_cons]
      exact ⟨h.1,by rw [h.2]; dsimp only [f]; omega⟩
  exact ⟨(hFold _).1,(hFold _).2.trans (Nat.add_comm _ _)⟩

/-- Count the main balance and certificate scans of `check`. This
does not build or zip the split arc list. -/
def checkWithVisits {n : ℕ} (index : Vertex V → Fin n) (value : ℕ) (price : Vector ℤ n)
    (rows : List (Row V)) : Bool × ℕ :=
  let balance := foldWithVisits (addRow index) (Vector.replicate n 0) rows
  let reduced := allWithVisits (rowOK index price) rows
  if reduced.1 then
    let demands := allWithVisits (fun i => decide (read balance.1 i = demandAt index value i)) (List.finRange n)
    (demands.1, balance.2+reduced.2+demands.2+2*n+2)
  else (false,balance.2+reduced.2+n+1)

omit [DecidableEq V] [Fintype V] in
theorem checkWithVisits_spec {n : ℕ} (index : Vertex V → Fin n) (value : ℕ) (price : Vector ℤ n)
    (rows : List (Row V)) :
    (checkWithVisits index value price rows).1 = check index value price rows ∧
      (checkWithVisits index value price rows).2 ≤ 2*rows.length+3*n+5 := by
  let scan := allWithVisits (rowOK index price) rows
  let balance := foldWithVisits (addRow index) (Vector.replicate n 0) rows
  have hBalance := foldWithVisits_spec (addRow index) (Vector.replicate n 0) rows
  have hRows := allWithVisits_spec (rowOK index price) rows
  have hDemand := allWithVisits_spec (fun i => decide (read balance.1 i = demandAt index value i)) (List.finRange n)
  have hDemandVisits := hDemand.2
  rw [List.length_finRange] at hDemandVisits
  by_cases hOK : scan.1
  · have hTrue : (allWithVisits (rowOK index price) rows).1 = true := hOK
    have hAll : rows.all (rowOK index price) = true := hRows.1.symm.trans hTrue
    unfold checkWithVisits check balanceTable
    simp only [hTrue,ite_true,hAll,Bool.true_and]
    constructor
    · exact hDemand.1.trans (by rw [hBalance.1])
    · have hv : balance.2 = rows.length+1 := hBalance.2
      change balance.2+scan.2+
        (allWithVisits (fun i => decide (read balance.1 i = demandAt index value i)) (List.finRange n)).2+
        2*n+2 ≤ _
      have hr : scan.2 ≤ rows.length+1 := hRows.2
      omega
  · have hFalse : (allWithVisits (rowOK index price) rows).1 = false := Bool.eq_false_iff.mpr hOK
    have hAll : rows.all (rowOK index price) = false := hRows.1.symm.trans hFalse
    unfold checkWithVisits check balanceTable
    simp only [hFalse,Bool.false_eq_true,ite_false,hAll,Bool.false_and,true_and,hBalance.2]
    omega

/-- Include length checking and the zip of arc amounts, after the
literal call to `arcs`. Charges count structural scan dispatches. -/
def checkSplitWithVisits {n : ℕ} (index : Vertex V → Fin n) (cap value : ℕ) (price : Vector ℤ n)
    (vertices : List V) (edges : List (V × V)) (values : List ℕ) : Bool × ℕ :=
  let network := arcs cap vertices edges
  let lengthWork := network.length+values.length+3
  if network.length = values.length then
    let verified := checkWithVisits index value price (network.zipWith Row.mk values)
    (verified.1,verified.2+lengthWork+network.length+1)
  else (false,lengthWork)

omit [Fintype V] in
theorem checkSplitWithVisits_spec {n : ℕ} (index : Vertex V → Fin n) (cap value : ℕ) (price : Vector ℤ n)
    (vertices : List V) (edges : List (V × V)) (values : List ℕ) :
    (checkSplitWithVisits index cap value price vertices edges values).1 =
      checkSplit index cap value price vertices edges values ∧
    (checkSplitWithVisits index cap value price vertices edges values).2 ≤
      4*(arcs cap vertices edges).length+values.length+3*n+9 := by
  unfold checkSplitWithVisits checkSplit
  dsimp only
  by_cases hLength : (arcs cap vertices edges).length = values.length
  · simp only [hLength,ite_true,decide_true,Bool.true_and]
    obtain ⟨hResult,hWork⟩ := checkWithVisits_spec index value price ((arcs cap vertices edges).zipWith Row.mk values)
    refine ⟨hResult,?_⟩
    rw [List.length_zipWith,min_eq_left hLength.le] at hWork
    omega
  · simp only [hLength,ite_false,decide_false,Bool.false_and,true_and]
    omega

def checkPackedWithVisits {n : ℕ} (cap value : ℕ) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ) : Bool × ℕ :=
  checkSplitWithVisits (compactIndex n) cap value price (List.finRange n) edges values

theorem checkPackedWithVisits_spec {n : ℕ} (cap value : ℕ) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ) :
    (checkPackedWithVisits cap value price edges values).1 = checkPacked cap value price edges values ∧
    (checkPackedWithVisits cap value price edges values).2 ≤ 4*(edges.length+6*n+1)+values.length+3*(4*n+2)+9 := by
  simpa only [checkPackedWithVisits,checkPacked,arcs_length,List.length_finRange] using
    checkSplitWithVisits_spec (compactIndex n) cap value price (List.finRange n) edges values

theorem checkPackedWithVisits_accepted_budget {n m : ℕ} (cap value : ℕ) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ) (hDim : n ≤ 2*m) (hEdges : edges.length ≤ m)
    (hAccept : checkPacked cap value price edges values = true) :
    (checkPackedWithVisits cap value price edges values).2 ≤ 89*m+20 := by
  have hBudget := (checkPackedWithVisits_spec cap value price edges values).2
  have hLength : (arcs cap (List.finRange n) edges).length = values.length := by
    simp only [checkPacked,checkSplit,Bool.and_eq_true,decide_eq_true_eq] at hAccept
    exact hAccept.1
  rw [arcs_length,List.length_finRange] at hLength
  omega

end GreedyShortcuts.ChainCoverFlow.SparseCertificate
