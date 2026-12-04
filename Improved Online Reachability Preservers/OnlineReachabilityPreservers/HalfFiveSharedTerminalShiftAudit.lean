import OnlineReachabilityPreservers.HalfFiveShiftedBlockingSites
import OnlineReachabilityPreservers.ColoredRectangularOwnerSupport

/-! A shared terminal with private three-bridges and two-step returns. -/
namespace OnlineReachabilityPreservers
namespace SharedTerminalTile

open Finset

local notation "Before" => SourceAudit.BeforeIn

abbrev Vertex (g : ℕ) := Option (Fin 3 × Fin g)

def center (g : ℕ) : Vertex g := none
def middle {g : ℕ} (j : Fin g) : Vertex g := some (0,j)
def start {g : ℕ} (j : Fin g) : Vertex g := some (1,j)
def join {g : ℕ} (j : Fin g) : Vertex g := some (2,j)

def inRow {g : ℕ} (pad : ℕ) (j : Fin g) : Fin (5*g+pad) := ⟨2*j.val, by omega⟩
def riverRow {g : ℕ} (pad : ℕ) (j : Fin g) : Fin (5*g+pad) := ⟨2*j.val+1, by omega⟩
def outRow {g : ℕ} (pad : ℕ) (j : Fin g) : Fin (5*g+pad) := ⟨2*g+2*j.val, by omega⟩
def finalRow {g : ℕ} (pad : ℕ) (j : Fin g) : Fin (5*g+pad) := ⟨2*g+2*j.val+1, by omega⟩
def prefixRow {g : ℕ} (pad : ℕ) (j : Fin g) : Fin (5*g+pad) := ⟨4*g+j.val, by omega⟩

def rows (g pad : ℕ) (i : Fin (5*g+pad)) : List (Vertex g) :=
  if early : i.val < 2*g then
    let j : Fin g := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then [middle j, center g] else [start j, center g]
  else if late : i.val < 4*g then
    let j : Fin g := ⟨(i.val-2*g)/2, by omega⟩
    if i.val % 2 = 0 then [center g, middle j] else [join j, center g]
  else if headLeg : i.val < 5*g then
    let j : Fin g := ⟨i.val-4*g, by omega⟩
    [start j, join j]
  else [center g]

@[simp] theorem rows_in {g pad : ℕ} (j : Fin g) :
    rows g pad (inRow pad j) = [middle j,center g] := by
  have early : 2*j.val < 2*g := by omega
  have parity : 2*j.val % 2 = 0 := by omega
  simp only [rows,inRow,early,dite_eq_left,parity,ite_true]
  have equal : (⟨2*j.val/2, by omega⟩ : Fin g) = j := by
    apply Fin.ext
    dsimp
    omega
  rw [equal]

@[simp] theorem rows_river {g pad : ℕ} (j : Fin g) :
    rows g pad (riverRow pad j) = [start j,center g] := by
  have early : 2*j.val+1 < 2*g := by omega
  have parity : ¬ (2*j.val+1) % 2 = 0 := by omega
  simp only [rows,riverRow,early,dite_eq_left,parity,ite_false]
  have equal : (⟨(2*j.val+1)/2, by omega⟩ : Fin g) = j := by
    apply Fin.ext
    dsimp
    omega
  rw [equal]

@[simp] theorem rows_out {g pad : ℕ} (j : Fin g) :
    rows g pad (outRow pad j) = [center g,middle j] := by
  have early : ¬ 2*g+2*j.val < 2*g := by omega
  have late : 2*g+2*j.val < 4*g := by omega
  have parity : (2*g+2*j.val) % 2 = 0 := by omega
  simp only [rows,outRow,early,dite_false,late,dite_eq_left,parity,ite_true]
  have equal : (⟨(2*g+2*j.val-2*g)/2, by omega⟩ : Fin g) = j := by
    apply Fin.ext
    dsimp
    omega
  rw [equal]

@[simp] theorem rows_final {g pad : ℕ} (j : Fin g) :
    rows g pad (finalRow pad j) = [join j,center g] := by
  have early : ¬ 2*g+2*j.val+1 < 2*g := by omega
  have late : 2*g+2*j.val+1 < 4*g := by omega
  have parity : ¬ (2*g+2*j.val+1) % 2 = 0 := by omega
  simp only [rows,finalRow,early,dite_false,late,dite_eq_left,parity,ite_false]
  have equal : (⟨(2*g+2*j.val+1-2*g)/2, by omega⟩ : Fin g) = j := by
    apply Fin.ext
    dsimp
    omega
  rw [equal]

@[simp] theorem rows_prefix {g pad : ℕ} (j : Fin g) :
    rows g pad (prefixRow pad j) = [start j,join j] := by
  have early : ¬ 4*g+j.val < 2*g := by omega
  have late : ¬ 4*g+j.val < 4*g := by omega
  have headLeg : 4*g+j.val < 5*g := by omega
  have same : (⟨4*g+j.val-4*g,by omega⟩ : Fin g) = j := by
    apply Fin.ext
    change 4*g+j.val-4*g = j.val
    omega
  simp only [rows,prefixRow,early,late,dite_false,headLeg,dite_eq_left,same]

private theorem covered_rows {g pad : ℕ} (i : Fin (5*g+pad)) :
    (∃ j : Fin g, i = inRow pad j ∨ i = riverRow pad j ∨ i = outRow pad j ∨
      i = finalRow pad j ∨ i = prefixRow pad j) ∨ 5*g ≤ i.val := by
  by_cases early : i.val < 2*g
  · let j : Fin g := ⟨i.val/2,by omega⟩
    refine Or.inl ⟨j,?_⟩
    by_cases even : i.val%2 = 0
    · left
      apply Fin.ext
      dsimp [j,inRow]
      omega
    · apply Or.inr
      left
      apply Fin.ext
      dsimp [j,riverRow]
      omega
  by_cases late : i.val < 4*g
  · let j : Fin g := ⟨(i.val-2*g)/2,by omega⟩
    refine Or.inl ⟨j,Or.inr (Or.inr ?_)⟩
    by_cases even : i.val%2 = 0
    · left
      apply Fin.ext
      dsimp [j,outRow]
      omega
    · apply Or.inr
      left
      apply Fin.ext
      dsimp [j,finalRow]
      omega
  by_cases headLeg : i.val < 5*g
  · refine Or.inl ⟨⟨i.val-4*g,by omega⟩,Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    apply Fin.ext
    dsimp [prefixRow]
    omega
  exact Or.inr (by omega)

theorem rows_pad {g pad : ℕ} {i : Fin (5*g+pad)} (beyond : 5*g ≤ i.val) :
    rows g pad i = [center g] := by
  have early : ¬ i.val < 2*g := by omega
  have late : ¬ i.val < 4*g := by omega
  have headLeg : ¬ i.val < 5*g := by omega
  simp [rows,early,late,headLeg]

theorem rows_nodup {g pad : ℕ} (i : Fin (5*g+pad)) : (rows g pad i).Nodup := by
  rcases covered_rows i with ⟨j,rfl | rfl | rfl | rfl | rfl⟩ | beyond
  all_goals first | simp [center,middle,start,join] | simp [rows_pad beyond]

/-- The five comparisons in each two-step return and its three-bridge. -/
inductive TileStep {g pad : ℕ} : Fin (5*g+pad) → Vertex g → Vertex g → Prop
  | incoming (j : Fin g) : TileStep (inRow pad j) (middle j) (center g)
  | river (j : Fin g) : TileStep (riverRow pad j) (start j) (center g)
  | out (j : Fin g) : TileStep (outRow pad j) (center g) (middle j)
  | final (j : Fin g) : TileStep (finalRow pad j) (join j) (center g)
  | headLeg (j : Fin g) : TileStep (prefixRow pad j) (start j) (join j)

private theorem before_A_pair {A : Type*} [DecidableEq A] {I : Type*} {f : I → List A}
    {i : I} {a b x y : A} (eq : f i = [a,b]) (ne : a ≠ b) :
    Before f i x y ↔ x = a ∧ y = b := by
  unfold SourceAudit.BeforeIn
  rw [eq]
  constructor
  · rintro ⟨hx,hy,lt⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (lt_irrefl _ lt).elim
      · exact ⟨rfl,List.mem_singleton.mp hy⟩
    · obtain rfl := List.mem_singleton.mp hx
      rcases List.mem_cons.mp hy with rfl | hy
      · simp at lt
      · obtain rfl := List.mem_singleton.mp hy
        exact (lt_irrefl _ lt).elim
  · rintro ⟨rfl,rfl⟩
    simp [ne]

theorem tileStep_iff {g pad : ℕ} {i : Fin (5*g+pad)} {x y : Vertex g} :
    TileStep i x y ↔ Before (rows g pad) i x y := by
  constructor
  · intro h
    cases h
    all_goals exact (before_A_pair (by simp) (by simp [center,middle,start,join])).mpr ⟨rfl,rfl⟩
  · intro step
    rcases covered_rows i with ⟨j,rfl | rfl | rfl | rfl | rfl⟩ | beyond
    · obtain ⟨rfl,rfl⟩ := (before_A_pair (rows_in j) (by simp [middle,center])).mp step
      exact .incoming _
    · obtain ⟨rfl,rfl⟩ := (before_A_pair (rows_river j) (by simp [start,center])).mp step
      exact .river _
    · obtain ⟨rfl,rfl⟩ := (before_A_pair (rows_out j) (by simp [center,middle])).mp step
      exact .out _
    · obtain ⟨rfl,rfl⟩ := (before_A_pair (rows_final j) (by simp [join,center])).mp step
      exact .final _
    · obtain ⟨rfl,rfl⟩ := (before_A_pair (rows_prefix j) (by simp [start,join])).mp step
      exact .headLeg _
    · have one := step.1
      have two := step.2.1
      rw [rows_pad beyond] at one two
      exact (listBefore_ne step ((List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm)).elim


private theorem TileStep.from_middle {g pad : ℕ} {i : Fin (5*g+pad)} {j : Fin g} {y : Vertex g}
    (h : TileStep i (middle j) y) : i = inRow pad j ∧ y = center g := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem TileStep.from_join {g pad : ℕ} {i : Fin (5*g+pad)} {j : Fin g} {y : Vertex g}
    (h : TileStep i (join j) y) : i = finalRow pad j ∧ y = center g := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem TileStep.to_middle {g pad : ℕ} {i : Fin (5*g+pad)} {j : Fin g} {x : Vertex g}
    (h : TileStep i x (middle j)) : i = outRow pad j ∧ x = center g := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem TileStep.to_join {g pad : ℕ} {i : Fin (5*g+pad)} {j : Fin g} {x : Vertex g}
    (h : TileStep i x (join j)) : i = prefixRow pad j ∧ x = start j := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem TileStep.from_start {g pad : ℕ} {i : Fin (5*g+pad)} {j : Fin g} {y : Vertex g}
    (h : TileStep i (start j) y) :
    (i = riverRow pad j ∧ y = center g) ∨ (i = prefixRow pad j ∧ y = join j) := by
  cases h with
  | river => exact Or.inl ⟨rfl,rfl⟩
  | headLeg => exact Or.inr ⟨rfl,rfl⟩


private theorem TileStep.sameRow {g pad : ℕ} {i j : Fin (5*g+pad)} {x y : Vertex g}
    (one : TileStep i x y) (two : TileStep j x y) : i = j := by
  cases one with
  | incoming => exact (two.from_middle).1.symm
  | final => exact (two.from_join).1.symm
  | out => exact (two.to_middle).1.symm
  | headLeg => exact (two.to_join).1.symm
  | river =>
    rcases two.from_start with compatible | impossible
    · exact compatible.1.symm
    · simp [center,join] at impossible

private theorem TileStep.roles {g pad : ℕ} {i : Fin (5*g+pad)} {x y : Vertex g}
    (h : TileStep i x y) : ∃ j : Fin g,
      (i = inRow pad j ∧ x = middle j ∧ y = center g) ∨
      (i = riverRow pad j ∧ x = start j ∧ y = center g) ∨
      (i = outRow pad j ∧ x = center g ∧ y = middle j) ∨
      (i = finalRow pad j ∧ x = join j ∧ y = center g) ∨
      (i = prefixRow pad j ∧ x = start j ∧ y = join j) := by
  cases h with
  | incoming j => exact ⟨j,Or.inl ⟨rfl,rfl,rfl⟩⟩
  | river j => exact ⟨j,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  | out j => exact ⟨j,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩
  | final j => exact ⟨j,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))⟩
  | headLeg j => exact ⟨j,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))⟩

/-- Every detour of a shortcut is the two-step path in a tile triangle;
its final row is later than the shortcut. -/
theorem rows_halfFree (g pad k : ℕ) : HalfBridgeFree (Before (rows g pad)) k := by
  intro d _ b earlier
  let first : Fin (d+1) := 0
  let last := Fin.last d
  have firstStep : TileStep (b.arc first) (b.vertex 0) (b.vertex first.succ) :=
    tileStep_iff.mpr (b.arcStep first)
  have finalStep : TileStep (b.arc last) (b.vertex last.castSucc) (b.vertex (Fin.last (d+1))) := by
    simpa only [last,Fin.succ_last] using tileStep_iff.mpr (b.arcStep last)
  have river := tileStep_iff.mpr b.riverStep
  by_cases short : d=0
  · subst d
    change TileStep (b.arc last) (b.vertex 0) (b.vertex (Fin.last 1)) at finalStep
    exact b.river_ne_arc last (river.sameRow finalStep)
  have noEarlyEnd : b.vertex first.succ ≠ b.vertex (Fin.last (d+1)) := fun same =>
    (show first.succ ≠ Fin.last (d+1) by
      intro eq
      have values := congrArg Fin.val eq
      change 1 = d+1 at values
      omega) (b.distinctVertices same)
  have noLateStart : b.vertex last.castSucc ≠ b.vertex 0 := fun same =>
    (show last.castSucc ≠ 0 by exact fun eq => short (congrArg Fin.val eq)) (b.distinctVertices same)
  obtain ⟨j,one | two | three | four | five⟩ := river.roles
  · exact noEarlyEnd (((one.2.1 ▸ firstStep).from_middle).2.trans one.2.2.symm)
  · obtain ⟨_,direct⟩ | ⟨_, via⟩ := (two.2.1 ▸ firstStep).from_start
    · exact noEarlyEnd (direct.trans two.2.2.symm)
    let second : Fin (d+1) := ⟨1,by omega⟩
    have step : TileStep (b.arc second) (join j) (b.vertex second.succ) := by
      have startsSecond : second.castSucc = first.succ := Fin.ext rfl
      simpa only [startsSecond,via] using tileStep_iff.mpr (b.arcStep second)
    obtain ⟨row,equal⟩ := step.from_join
    have same := b.distinctVertices (equal.trans two.2.2.symm)
    have size : d=1 := by
      have values := congrArg Fin.val same
      change 2=d+1 at values
      omega
    have index : second = Fin.last d := Fin.ext size.symm
    rw [← index, row, two.1] at earlier
    change 2*g+2*j.val+1 < 2*j.val+1 at earlier
    omega
  · exact noLateStart (((three.2.2 ▸ finalStep).to_middle).2.trans three.2.1.symm)
  · exact noEarlyEnd (((four.2.1 ▸ firstStep).from_join).2.trans four.2.2.symm)
  · exact noLateStart (((five.2.2 ▸ finalStep).to_join).2.trans five.2.1.symm)


private theorem middle_mem {g pad : ℕ} {i : Fin (5*g+pad)} (j : Fin g) :
    middle j ∈ rows g pad i ↔ i = inRow pad j ∨ i = outRow pad j := by
  constructor
  · intro on
    rcases covered_rows i with ⟨a,rfl | rfl | rfl | rfl | rfl⟩ | beyond
    · have eq : j = a := by simpa [middle,center] using on
      exact Or.inl (congrArg (inRow pad) eq.symm)
    · simp [middle,start,center] at on
    · have eq : j = a := by simpa [middle,center] using on
      exact Or.inr (congrArg (outRow pad) eq.symm)
    · simp [middle,join,center] at on
    · simp [middle,start,join] at on
    · simp [rows_pad beyond, middle,center] at on
  · rintro (rfl | rfl) <;> simp

private theorem start_mem {g pad : ℕ} {i : Fin (5*g+pad)} (j : Fin g) :
    start j ∈ rows g pad i ↔ i = riverRow pad j ∨ i = prefixRow pad j := by
  constructor
  · intro on
    rcases covered_rows i with ⟨a,rfl | rfl | rfl | rfl | rfl⟩ | beyond
    · simp [start,middle,center] at on
    · have eq : j = a := by simpa [start,center] using on
      exact Or.inl (congrArg (riverRow pad) eq.symm)
    · simp [start,middle,center] at on
    · simp [start,join,center] at on
    · have eq : j = a := by simpa [start,join] using on
      exact Or.inr (congrArg (prefixRow pad) eq.symm)
    · simp [rows_pad beyond, start,center] at on
  · rintro (rfl | rfl) <;> simp

private theorem join_mem {g pad : ℕ} {i : Fin (5*g+pad)} (j : Fin g) :
    join j ∈ rows g pad i ↔ i = finalRow pad j ∨ i = prefixRow pad j := by
  constructor
  · intro on
    rcases covered_rows i with ⟨a,rfl | rfl | rfl | rfl | rfl⟩ | beyond
    · simp [join,middle,center] at on
    · simp [join,start,center] at on
    · simp [join,middle,center] at on
    · have eq : j = a := by simpa [join,center] using on
      exact Or.inl (congrArg (finalRow pad) eq.symm)
    · have eq : j = a := by simpa [join,start] using on
      exact Or.inr (congrArg (prefixRow pad) eq.symm)
    · simp [rows_pad beyond, join,center] at on
  · rintro (rfl | rfl) <;> simp

private theorem center_mem {g pad : ℕ} {i : Fin (5*g+pad)} :
    center g ∈ rows g pad i ↔ i.val < 4*g ∨ 5*g ≤ i.val := by
  rcases covered_rows i with ⟨j,rfl | rfl | rfl | rfl | rfl⟩ | beyond
  · exact iff_of_true (by rw [rows_in]; simp)
      (Or.inl (by change 2*j.val < 4*g; omega))
  · exact iff_of_true (by rw [rows_river]; simp)
      (Or.inl (by change 2*j.val+1 < 4*g; omega))
  · exact iff_of_true (by rw [rows_out]; simp)
      (Or.inl (by change 2*g+2*j.val < 4*g; omega))
  · exact iff_of_true (by rw [rows_final]; simp)
      (Or.inl (by change 2*g+2*j.val+1 < 4*g; omega))
  · exact iff_of_false (by rw [rows_prefix]; simp [center,start,join])
      (by change ¬(4*g+j.val < 4*g ∨ 5*g ≤ 4*g+j.val); omega)
  · exact iff_of_true (by rw [rows_pad beyond]; simp) (Or.inr beyond)

private theorem ranks_of_pair {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I]
    (paths : I → List V) {v : V} {i j : I} (early : i < j)
    (occ : ∀ a, v ∈ paths a ↔ a = i ∨ a = j) :
    listVertexArrivalRank paths i v = 0 ∧ listVertexArrivalRank paths j v = 1 := by
  have exactly : occurrences (fun a => (paths a).toFinset) v = {i,j} := by
    ext a
    simp only [mem_occurrences,List.mem_toFinset,occ,mem_insert,mem_singleton]
  unfold listVertexArrivalRank
  rw [exactly]
  have first : predecessors ({i,j} : Finset I) i = ∅ := by
    ext a
    simp only [predecessors,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl | rfl,lt⟩
    · exact (lt_irrefl _ lt).elim
    · exact (lt_asymm early lt).elim
  have second : predecessors ({i,j} : Finset I) j = {i} := by
    ext a
    simp only [predecessors,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun ⟨eq,lt⟩ => eq.resolve_right (fun equal => (lt_irrefl _ (equal ▸ lt)).elim),
      fun eq => ⟨Or.inl eq,eq.symm ▸ early⟩⟩
  simp [first,second]

theorem middle_ranks {g pad : ℕ} (j : Fin g) :
    listVertexArrivalRank (rows g pad) (inRow pad j) (middle j) = 0 ∧
    listVertexArrivalRank (rows g pad) (outRow pad j) (middle j) = 1 :=
  ranks_of_pair _ (by change 2*j.val < 2*g+2*j.val; omega) (fun _ => middle_mem j)

theorem start_ranks {g pad : ℕ} (j : Fin g) :
    listVertexArrivalRank (rows g pad) (riverRow pad j) (start j) = 0 ∧
    listVertexArrivalRank (rows g pad) (prefixRow pad j) (start j) = 1 :=
  ranks_of_pair _ (by change 2*j.val+1 < 4*g+j.val; omega) (fun _ => start_mem j)

theorem join_ranks {g pad : ℕ} (j : Fin g) :
    listVertexArrivalRank (rows g pad) (finalRow pad j) (join j) = 0 ∧
    listVertexArrivalRank (rows g pad) (prefixRow pad j) (join j) = 1 :=
  ranks_of_pair _ (by change 2*g+2*j.val+1 < 4*g+j.val; omega) (fun _ => join_mem j)

theorem center_rank {g pad : ℕ} (i : Fin (5*g+pad)) (early : i.val ≤ 4*g) :
    listVertexArrivalRank (rows g pad) i (center g) = i.val := by
  unfold listVertexArrivalRank
  have predecessor : predecessors (occurrences (fun i => (rows g pad i).toFinset) (center g)) i =
      Finset.Iio i := by
    ext j
    simp only [predecessors,mem_filter,mem_occurrences,List.mem_toFinset,center_mem,mem_Iio]
    exact ⟨And.right,fun lt => ⟨Or.inl ((show j.val < i.val from lt).trans_le early),lt⟩⟩
  rw [predecessor, Fin.card_Iio]


/-- The local return at petal j can follow the corresponding three-bridge
if its incident copies match at all five joins. -/
def primaryPattern {g : ℕ} (pad : ℕ) (j : Fin g) :
    HalfFiveTerminalPattern (rows g pad) (center g) := by
  let tri : Bridge (Before (rows g pad)) 1 :=
    threeListBridge (a := prefixRow pad j) (b := finalRow pad j) (r := riverRow pad j)
      (x := start j) (y := join j) (z := center g)
      (by intro equal; have rank := congrArg Fin.val equal; dsimp [prefixRow,finalRow] at rank; omega)
      (by intro equal; have rank := congrArg Fin.val equal; dsimp [riverRow,prefixRow] at rank; omega)
      (by intro equal; have rank := congrArg Fin.val equal; dsimp [riverRow,finalRow] at rank; omega)
      (tileStep_iff.mp (.headLeg j)) (tileStep_iff.mp (.final j)) (tileStep_iff.mp (.river j))
  refine {
    triangle := tri
    terminal := rfl
    outRow := outRow pad j
    inRow := inRow pad j
    middle := middle j
    river_ne_out := ?_
    river_ne_in := ?_
    out_ne_arc := ?_
    in_ne_arc := ?_
    out_ne_in := ?_
    outStep := tileStep_iff.mp (.out j)
    inStep := tileStep_iff.mp (.incoming j)
    earlier := ?_
  }
  · intro eq
    have vals := congrArg Fin.val eq
    change 2*j.val+1 = 2*g+2*j.val at vals
    omega
  · intro eq
    have vals := congrArg Fin.val eq
    change 2*j.val+1 = 2*j.val at vals
    omega
  · intro i same
    fin_cases i
    · change outRow pad j = prefixRow pad j at same
      have vals := congrArg Fin.val same
      dsimp [outRow,prefixRow] at vals
      omega
    · change outRow pad j = finalRow pad j at same
      have vals := congrArg Fin.val same
      dsimp [outRow,finalRow] at vals
      omega
  · intro i same
    fin_cases i
    · change inRow pad j = prefixRow pad j at same
      have vals := congrArg Fin.val same
      dsimp [inRow,prefixRow] at vals
      omega
    · change inRow pad j = finalRow pad j at same
      have vals := congrArg Fin.val same
      dsimp [inRow,finalRow] at vals
      omega
  · intro eq
    have vals := congrArg Fin.val eq
    dsimp [outRow,inRow] at vals
    omega
  · change 2*j.val < 2*j.val+1
    omega

private theorem shift_aux_eq_zero {g s : ℕ} (fit : s < g-1) :
    (0+s)/g = (1+s)/g := by
  rw [Nat.div_eq_of_lt (by omega : 0+s < g), Nat.div_eq_of_lt (by omega : 1+s < g)]

/-- Every active petal forces a cut at one of its three private labels.
Activity is equality at the two adjacent early terminal incidences. -/
theorem active_needs_split {g pad : ℕ} (j : Fin g)
    (shift : Vertex g → ℕ)
    (fit : ∀ v, shift v < g)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths (rows g pad) g shift)) 5)
    (active : (2*j.val + shift (center g))/g = (2*j.val+1+shift (center g))/g) :
    shift (start j) = g-1 ∨ shift (join j) = g-1 ∨ shift (middle j) = g-1 := by
  by_contra! none
  have pos : 0 < g := Nat.zero_lt_of_lt j.isLt
  let s := shift (center g)
  let assigned (i : Fin (5*g+pad)) (v : Vertex g) :=
    (listVertexArrivalRank (rows g pad) i v + shift v)/g
  have earlyRank (i : Fin (5*g+pad)) (h : i.val ≤ 4*g) :
      assigned i (center g) = (i.val+s)/g := by
    dsimp only [assigned,s]
    rw [center_rank i h]
  have inRank : assigned (inRow pad j) (center g) = (2*j.val+s)/g :=
    earlyRank _ (by change 2*j.val ≤ 4*g; omega)
  have riverRank : assigned (riverRow pad j) (center g) = (2*j.val+1+s)/g :=
    earlyRank _ (by change 2*j.val+1 ≤ 4*g; omega)
  have outRank : assigned (outRow pad j) (center g) = (2*j.val+s)/g+2 := by
    rw [earlyRank _ (by change 2*g+2*j.val ≤ 4*g; omega)]
    change (2*g+2*j.val+s)/g = _
    rw [show 2*g+2*j.val+s = (2*j.val+s)+g*2 by omega, Nat.add_mul_div_left _ _ pos]
  have finalRank : assigned (finalRow pad j) (center g) = (2*j.val+1+s)/g+2 := by
    rw [earlyRank _ (by change 2*g+2*j.val+1 ≤ 4*g; omega)]
    change (2*g+2*j.val+1+s)/g = _
    rw [show 2*g+2*j.val+1+s = (2*j.val+1+s)+g*2 by omega, Nat.add_mul_div_left _ _ pos]
  let p := primaryPattern pad j
  have on : p.Realized assigned := by
    constructor
    · change assigned (riverRow pad j) (start j) = assigned (prefixRow pad j) (start j)
      dsimp only [assigned]
      rw [(start_ranks j).1,(start_ranks j).2]
      exact shift_aux_eq_zero (by have h := fit (start j); omega)
    · change assigned (prefixRow pad j) (join j) = assigned (finalRow pad j) (join j)
      dsimp only [assigned]
      rw [(join_ranks j).1,(join_ranks j).2]
      exact (shift_aux_eq_zero (by have h := fit (join j); omega)).symm
    · change assigned (finalRow pad j) (center g) = assigned (outRow pad j) (center g)
      rw [outRank,finalRank,active]
    · change assigned (outRow pad j) (middle j) = assigned (inRow pad j) (middle j)
      dsimp only [assigned]
      rw [(middle_ranks j).1,(middle_ranks j).2]
      exact (shift_aux_eq_zero (by have h := fit (middle j); omega)).symm
    · change assigned (inRow pad j) (center g) = assigned (riverRow pad j) (center g)
      rwa [inRank,riverRank]
    · change assigned (finalRow pad j) (center g) ≠ assigned (riverRow pad j) (center g)
      rw [finalRank,riverRank]
      omega
  exact p.realized_forbids_halfFive assigned rows_nodup (rows_halfFree g pad 5) on
    ((shiftedListVertexPaths_halfFree_five_iff_ranked rows_nodup g shift).mp safe)


private theorem auxiliary_degree {g pad : ℕ} {v : Vertex g} (aux : v ≠ center g) :
    (occurrences (fun i => (rows g pad i).toFinset) v).card = 2 := by
  cases v with
  | none => exact (aux rfl).elim
  | some pair =>
    obtain ⟨a,j⟩ := pair
    have pairCount {i k : Fin (5*g+pad)} (different : i ≠ k)
        (on : ∀ r, some (a,j) ∈ rows g pad r ↔ r=i ∨ r=k) :
        (occurrences (fun i => (rows g pad i).toFinset) (some (a,j))).card = 2 := by
      have exactOcc : occurrences (fun i => (rows g pad i).toFinset) (some (a,j)) = {i,k} := by
        ext r
        simp only [mem_occurrences,List.mem_toFinset,on,mem_insert,mem_singleton]
      rw [exactOcc,card_insert_of_notMem (notMem_singleton.mpr different),card_singleton]
    fin_cases a
    · exact pairCount (by intro eq; have h := congrArg Fin.val eq; dsimp [inRow,outRow] at h; omega)
        (fun _ => middle_mem j)
    · exact pairCount (by intro eq; have h := congrArg Fin.val eq; dsimp [riverRow,prefixRow] at h; omega)
        (fun _ => start_mem j)
    · exact pairCount (by intro eq; have h := congrArg Fin.val eq; dsimp [finalRow,prefixRow] at h; omega)
        (fun _ => join_mem j)

set_option maxRecDepth 10000 in
private theorem center_degree_37 :
    (occurrences (fun i => (rows 37 666 i).toFinset) (center 37)).card = 814 := by
  decide +kernel

private def active37 (s : ℕ) : Finset (Fin 37) :=
  univ.filter fun j => (2*j.val+s)/37 = (2*j.val+1+s)/37

set_option maxRecDepth 10000 in
private theorem active37_card (s : ℕ) (fit : s < 37) : (active37 s).card = 36 := by
  have exactCount : ∀ a : Fin 37, (active37 a.val).card = 36 := by decide +kernel
  exact exactCount ⟨s,fit⟩

private theorem inject_aux_label {g : ℕ} {i j : Fin g} {x : Vertex g}
    (fromI : x = start i ∨ x = join i ∨ x = middle i)
    (fromJ : x = start j ∨ x = join j ∨ x = middle j) : i = j := by
  rcases fromI with rfl | rfl | rfl <;> simpa [start,join,middle] using fromJ

set_option maxRecDepth 10000 in
/-- A safe shift of the 37-petal tile needs at least 169 occupied copies.
The three-halves allowance for its 112 labels is 168. -/
theorem shifted37_support_lower (shift : Vertex 37 → ℕ) (fit : ∀ v, shift v < 37)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths (rows 37 666) 37 shift)) 5) :
    169 ≤ (univ.biUnion fun i => (shiftedListVertexPaths (rows 37 666) 37 shift i).toFinset).card := by
  classical
  let splitAux : Finset (Vertex 37) :=
    univ.filter fun v => v ≠ center 37 ∧ shift v = 36
  let active := active37 (shift (center 37))
  have chooseLabel (j : Fin 37) (on : j ∈ active) :
      ∃ v ∈ splitAux, v = start j ∨ v = join j ∨ v = middle j := by
    have inner := active_needs_split (pad := 666) j shift fit safe (mem_filter.mp on).2
    rcases inner with one | two | three
    · exact ⟨start j,mem_filter.mpr ⟨mem_univ _,by simp [start,center],one⟩,Or.inl rfl⟩
    · exact ⟨join j,mem_filter.mpr ⟨mem_univ _,by simp [join,center],two⟩,Or.inr (Or.inl rfl)⟩
    · exact ⟨middle j,mem_filter.mpr ⟨mem_univ _,by simp [middle,center],three⟩,Or.inr (Or.inr rfl)⟩
  choose label labeled fromPetal using fun j : active => chooseLabel j j.property
  have enoughExtra : 36 ≤ splitAux.card := by
    have size : active.card ≤ splitAux.card := by
      rw [← card_attach]
      exact card_le_card_of_injOn label (fun j _ => labeled j)
        (fun i _ j _ eq => Subtype.ext (inject_aux_label (fromPetal i) (eq ▸ fromPetal j)))
    exact (active37_card _ (fit _)).symm.le.trans size
  let d (v : Vertex 37) := (occurrences (fun i => (rows 37 666 i).toFinset) v).card
  have degreePositive (v : Vertex 37) : 0 < d v := by
    by_cases same : v = center 37
    · rw [same]
      dsimp only [d]
      rw [center_degree_37]
      decide
    · dsimp only [d]
      rw [auxiliary_degree (pad := 666) same]
      decide
  have activeAll : (univ.biUnion fun i => (rows 37 666 i).toFinset) = (univ : Finset (Vertex 37)) := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨i,on⟩ := card_pos.mp (degreePositive v)
    exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_occurrences (marks := fun j => (rows 37 666 j).toFinset)).mp on⟩
  rw [shiftedListVertexPaths_support_exact _ (by decide : 0 < 37) shift fit, activeAll]
  let copies (v : Vertex 37) := (d v-1+shift v)/37+1
  change 169 ≤ ∑ v, copies v
  let aux := (univ : Finset (Vertex 37)).erase (center 37)
  have centerCount : 22 ≤ copies (center 37) := by
    dsimp only [copies,d]
    rw [center_degree_37]
    have lo : 21 ≤ (814-1+shift (center 37))/37 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega
  have auxCount : aux.card = 111 := by decide
  have subset : splitAux ⊆ aux := fun v on => mem_erase.mpr ⟨(mem_filter.mp on).2.1,mem_univ _⟩
  have splitLower : ∑ v ∈ splitAux, 2 ≤ ∑ v ∈ splitAux, copies v := by
    apply sum_le_sum
    intro v on
    obtain ⟨apart,high⟩ := (mem_filter.mp on).2
    dsimp only [copies,d]
    rw [auxiliary_degree (pad := 666) apart,high]
  have others : (aux\splitAux).card ≤ ∑ v ∈ aux\splitAux, copies v := by
    calc
      _ = ∑ _ ∈ aux\splitAux, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun v _ => Nat.le_add_left _ _)
  have auxLower : 147 ≤ ∑ v ∈ aux, copies v := by
    rw [sum_const,smul_eq_mul] at splitLower
    have totals := sum_sdiff (f := copies) subset
    have size := card_sdiff_add_card_eq_card subset
    omega
  have all := sum_erase_add (s := (univ : Finset (Vertex 37))) copies (mem_univ (center 37))
  change (∑ v ∈ aux, copies v) + copies (center 37) = ∑ v, copies v at all
  omega


private theorem rows_nonempty {g pad : ℕ} (i : Fin (5*g+pad)) : rows g pad i ≠ [] := by
  rcases covered_rows i with ⟨j,rfl | rfl | rfl | rfl | rfl⟩ | beyond
  all_goals first | solve | simp | simp [rows_pad beyond]

private theorem rows_length_le_two {g pad : ℕ} (i : Fin (5*g+pad)) : (rows g pad i).length ≤ 2 := by
  rcases covered_rows i with ⟨j,rfl | rfl | rfl | rfl | rfl⟩ | beyond
  all_goals first | solve | simp | simp [rows_pad beyond]

set_option maxRecDepth 10000 in
private theorem tile37_mass : (∑ i, (rows 37 666 i).length) = 1036 := by
  decide +kernel

abbrev denseTile : Fin 851 → List (Vertex 37) := rows 37 666

abbrev DenseGroup := RectangularSupportGroup 16 851 10
abbrev DenseRow := LayeredRow 16 851 10
abbrev DenseVertex := LayeredOwner 16 851 10 × Vertex 37

noncomputable local instance : Fintype DenseGroup := by
  classical
  let _ := Fintype.ofFinite (ReducedWordBall (16*851) 10)
  exact inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (16*851) 10)))

noncomputable local instance : LinearOrder DenseGroup :=
  LinearOrder.lift' (Fintype.equivFin DenseGroup) (Fintype.equivFin DenseGroup).injective

def denseRows : DenseRow → List DenseVertex :=
  rectangularLayeredRows denseTile

private theorem denseGroup_positive : 0 < Fintype.card DenseGroup :=
  Fintype.card_pos_iff.mpr ⟨1⟩

private theorem dense_verts : Fintype.card DenseVertex = 1792 * Fintype.card DenseGroup := by
  have coeff : Fintype.card (Vertex 37) = 112 := by decide
  simp only [DenseVertex, LayeredOwner, Fintype.card_prod, Fintype.card_fin, coeff]
  change (16*Fintype.card DenseGroup)*112 = _
  ring

private theorem dense_rows : Fintype.card DenseRow = 851 * Fintype.card DenseGroup := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_congr (ofLex : DenseRow ≃ Fin 851 × DenseGroup)

private theorem dense_mass : (∑ i, (denseRows i).length) = 16576*Fintype.card DenseGroup := by
  unfold denseRows
  rw [rectangularLayeredRows_mass, tile37_mass]
  change (16*Fintype.card DenseGroup)*1036 = _
  ring

/-- Dense, distinct, nonempty and simple at the original path cap.
The original widths are 37 and 77. -/
theorem denseRows_spec :
    let n := Fintype.card DenseVertex
    let p := Fintype.card DenseRow
    let M := ∑ i, (denseRows i).length
    8*max n p < M ∧ 4*M/n = 37 ∧ 4*M/p = 77 ∧
    Function.Injective denseRows ∧ (∀ i, (denseRows i).Nodup ∧ denseRows i ≠ [] ∧ (denseRows i).length ≤ 4*M/p) ∧
    HalfBridgeFree (Before denseRows) 5 := by
  dsimp only
  rw [dense_verts,dense_rows,dense_mass]
  let H := Fintype.card DenseGroup
  have pLe : 851*H ≤ 1792*H := Nat.mul_le_mul_right _ (by decide)
  have D : 4*(16576*H)/(1792*H) = 37 := by
    rw [← Nat.mul_assoc,Nat.mul_div_mul_right _ _ denseGroup_positive]
  have L : 4*(16576*H)/(851*H) = 77 := by
    rw [← Nat.mul_assoc,Nat.mul_div_mul_right _ _ denseGroup_positive]
  refine ⟨?_,D,L,rectangularLayeredRows_distinct (tile := denseTile) (fun i => rows_nonempty (g := 37) (pad := 666) i) (by decide) (by decide),?_,?_⟩
  · rw [max_eq_left pLe, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) denseGroup_positive
  · intro i
    refine ⟨rectangularLayeredRows_simple (tile := denseTile) (fun j => rows_nodup (g := 37) (pad := 666) j) i,?_,?_⟩
    · apply List.ne_nil_of_length_pos
      rw [denseRows,rectangularLayeredRows_length]
      exact Nat.mul_pos (by decide) (List.length_pos_of_ne_nil (rows_nonempty (g := 37) (pad := 666) _))
    · rw [denseRows,rectangularLayeredRows_length,L]
      exact (Nat.mul_le_mul_left _ (rows_length_le_two (g := 37) (pad := 666) _)).trans (by decide)
  · exact rectangularLayeredRows_halfFree (tile := denseTile) (fun j => rows_nodup (g := 37) (pad := 666) j) (rows_halfFree 37 666 5) (by decide) (by decide)

/-- Any exclusion-preserving shift at the actual original degree width
needs strictly more than three halves of the original vertex budget. -/
theorem denseRows_shifted_support_obstruction
    (shift : DenseVertex → ℕ)
    (fit : ∀ v, shift v < 4*(∑ i, (denseRows i).length)/Fintype.card DenseVertex)
    (safe : HalfBridgeFree (Before (shiftedListVertexPaths denseRows
      (4*(∑ i, (denseRows i).length)/Fintype.card DenseVertex) shift)) 5) :
    let occupied := (univ.biUnion fun i =>
      (shiftedListVertexPaths denseRows (4*(∑ i, (denseRows i).length)/Fintype.card DenseVertex)
        shift i).toFinset).card
    2704*Fintype.card DenseGroup ≤ occupied ∧ 3*Fintype.card DenseVertex < 2*occupied := by
  dsimp only
  have width := denseRows_spec.2.1
  change 4*(∑ i, (denseRows i).length)/Fintype.card DenseVertex = 37 at width
  rw [width] at fit safe ⊢
  rw [dense_verts]
  have required := rectangularLayeredRows_shifted_support_lower (tile := denseTile)
    (fun j => rows_nodup (g := 37) (pad := 666) j) shifted37_support_lower shift fit safe
  constructor
  · calc
      _ = (16*Fintype.card DenseGroup)*169 := by ring
      _ ≤ _ := required
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 required)
  change 3*(1792*Fintype.card DenseGroup) < 2*((16*Fintype.card DenseGroup)*169)
  have lt := Nat.mul_lt_mul_of_pos_right (by decide : 3*1792 < 2*16*169) denseGroup_positive
  calc
    _ = (3*1792)*Fintype.card DenseGroup := by ring
    _ < (2*16*169)*Fintype.card DenseGroup := lt
    _ = _ := by ring

end SharedTerminalTile
end OnlineReachabilityPreservers
