import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair

/-! Rotated masks on paths and cycles and their edge counts. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- Translate a template by a phase on a cyclic index set. -/
def cycleRotatedSelection {n : ℕ} [NeZero n] (template : Finset (Fin n))
    (phase : Fin n) : Finset (Fin n) :=
  univ.filter (fun x => x-phase ∈ template)

@[simp] theorem mem_cycleRotatedSelection {n : ℕ} [NeZero n] {template : Finset (Fin n)}
    {phase x : Fin n} : x ∈ cycleRotatedSelection template phase ↔ x-phase ∈ template := by
  simp [cycleRotatedSelection]

theorem cycleRotatedSelection_card {n : ℕ} [NeZero n] (template : Finset (Fin n)) (phase : Fin n) :
    (cycleRotatedSelection template phase).card = template.card := by
  apply card_bij (fun x _ => x-phase)
  · intro x on
    exact mem_cycleRotatedSelection.mp on
  · intro a _ b _ eq
    exact sub_left_injective eq
  · intro x on
    exact ⟨x+phase,mem_cycleRotatedSelection.mpr (by simpa using on),by simp⟩

/-- Count the phases in which an edge is kept by counting adjacent
pairs in the unshifted template. -/
theorem cycleRotatedSelection_edge_count {n : ℕ} [NeZero n] (template : Finset (Fin n))
    (x : Fin n) :
    ((univ : Finset (Fin n)).filter
      (fun phase => x ∈ cycleRotatedSelection template phase ∧
        x+1 ∈ cycleRotatedSelection template phase)).card =
      (template.filter (fun y => y+1 ∈ template)).card := by
  apply card_bij (fun phase _ => x-phase)
  · intro phase on
    obtain ⟨left,right⟩ := (mem_filter.mp on).2
    have move : (x-phase)+1 = (x+1)-phase := by abel
    exact mem_filter.mpr ⟨mem_cycleRotatedSelection.mp left,
      move.symm ▸ mem_cycleRotatedSelection.mp right⟩
  · intro a _ b _ eq
    exact sub_right_injective eq
  · intro y on
    obtain ⟨first,second⟩ := mem_filter.mp on
    let phase := x-y
    have move : x-phase = y := by simp [phase]
    have moveNext : (x+1)-phase = y+1 := by rw [← move]; abel
    exact ⟨phase,mem_filter.mpr ⟨mem_univ _,mem_cycleRotatedSelection.mpr (move.symm ▸ first),
      mem_cycleRotatedSelection.mpr (moveNext.symm ▸ second)⟩,move⟩

private theorem cycle_succ_adj {n : ℕ} (x : Fin (n+3)) :
    (cycleGraph (n+3)).Adj x (x+1) :=
  cycleGraph_adj.mpr (Or.inr (by abel))

/-- With degree at most one in the template, an edge survives at most
one third of its uniformly spaced rotations. -/
theorem cycleRotatedSelection_edge_le_one_third {n : ℕ} (template : Finset (Fin (n+3)))
    (safe : HasAtMostOneNeighbor (cycleGraph (n+3)).Adj template) (x : Fin (n+3)) :
    3*((univ : Finset (Fin (n+3))).filter
      (fun phase => x ∈ cycleRotatedSelection template phase ∧
        x+1 ∈ cycleRotatedSelection template phase)).card ≤ n+3 := by
  classical
  rw [cycleRotatedSelection_edge_count]
  let good := template.filter (fun y => y+1 ∈ template)
  have triple {a : Fin (n+3)} (aa : a ∈ template) (ab : a+1 ∈ template)
      (ac : a+1+1 ∈ template) : False := by
    have same := safe ab aa ac (Or.inr (cycle_succ_adj a)) (Or.inl (cycle_succ_adj (a+1)))
    have bad : (0 : Fin (n+3)) = 1+1 := by
      have eq : a+0 = a+(1+1) := by simpa only [add_zero,← add_assoc] using same
      exact add_left_cancel eq
    have valEq := congrArg Fin.val bad
    have one : (1 : Fin (n+3)).val = 1 := by simp
    simp only [Fin.val_zero,Fin.val_add,one] at valEq
    rw [Nat.mod_eq_of_lt (show 1+1 < n+3 by omega)] at valEq
    omega
  have notNext {a : Fin (n+3)} (on : a ∈ good) : a+1 ∉ good := by
    intro next
    exact triple (mem_filter.mp on).1 (mem_filter.mp on).2 (mem_filter.mp next).2
  have notAfter {a : Fin (n+3)} (on : a ∈ good) : a+1+1 ∉ good := by
    intro next
    exact triple (mem_filter.mp on).1 (mem_filter.mp on).2 (mem_filter.mp next).1
  let shift : Fin (n+3) → Fin (n+3) := (·+1)
  let twice : Fin (n+3) → Fin (n+3) := fun y => y+1+1
  let middle := good.image shift
  let last := good.image twice
  have sizeMiddle : middle.card = good.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have sizeLast : last.card = good.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel (add_right_cancel h))
  have different : Disjoint good middle := disjoint_left.mpr fun y on onMiddle => by
    obtain ⟨a,member,eq⟩ := mem_image.mp onMiddle
    change a+1 = y at eq
    exact notNext member (eq.symm ▸ on)
  have differentLast : Disjoint (good ∪ middle) last := disjoint_left.mpr fun y on onLast => by
    obtain ⟨a,member,eq⟩ := mem_image.mp onLast
    change a+1+1 = y at eq
    rcases mem_union.mp on with direct | shifted
    · exact notAfter member (eq.symm ▸ direct)
    · obtain ⟨b,memberB,bEq⟩ := mem_image.mp shifted
      change b+1 = y at bEq
      have common : b = a+1 := add_right_cancel (bEq.trans eq.symm)
      exact notNext member (common ▸ memberB)
  have count := (card_le_card (subset_univ ((good ∪ middle) ∪ last)))
  rw [card_union_of_disjoint differentLast, card_union_of_disjoint different,
    sizeMiddle,sizeLast,card_univ,Fintype.card_fin] at count
  change 3*good.card ≤ n+3
  omega

/-- Rotating a degree-one selection around a cycle preserves its
induced degree bound. -/
theorem cycleRotatedSelection_degreeOne {n : ℕ} {template : Finset (Fin (n+3))}
    (safe : HasAtMostOneNeighbor (cycleGraph (n+3)).Adj template) (phase : Fin (n+3)) :
    HasAtMostOneNeighbor (cycleGraph (n+3)).Adj (cycleRotatedSelection template phase) := by
  have shift {a b : Fin (n+3)} (edge : (cycleGraph (n+3)).Adj a b) :
      (cycleGraph (n+3)).Adj (a-phase) (b-phase) := by
    have ab : (a-phase)-(b-phase) = a-b := by abel
    have ba : (b-phase)-(a-phase) = b-a := by abel
    simpa only [cycleGraph_adj,ab,ba] using (cycleGraph_adj.mp edge)
  intro x y z onX onY onZ xy xz
  exact sub_left_injective (safe (mem_cycleRotatedSelection.mp onX) (mem_cycleRotatedSelection.mp onY)
    (mem_cycleRotatedSelection.mp onZ) (xy.imp shift shift) (xz.imp shift shift))

/-- On a path, omit the vertices in one of the three residue classes. -/
def pathResidueSelection (n : ℕ) (phase : Fin 3) : Finset (Fin n) :=
  univ.filter (fun x => x.val % 3 ≠ phase.val)

private theorem two_path_residues :
    ∀ r : Fin 3, ((univ : Finset (Fin 3)).filter (fun phase => r ≠ phase)).card = 2 := by
  decide +kernel

private theorem one_path_edge_residue :
    ∀ r s : Fin 3, r ≠ s →
      ((univ : Finset (Fin 3)).filter (fun phase => r ≠ phase ∧ s ≠ phase)).card = 1 := by
  decide +kernel

/-- Each path vertex is selected in exactly two of the three phases. -/
theorem pathResidueSelection_vertex_count {n : ℕ} (x : Fin n) :
    ((univ : Finset (Fin 3)).filter (fun phase => x ∈ pathResidueSelection n phase)).card = 2 := by
  let r : Fin 3 := ⟨x.val % 3,by omega⟩
  have selections :
      ((univ : Finset (Fin 3)).filter (fun phase => x ∈ pathResidueSelection n phase)) =
        univ.filter (fun phase => r ≠ phase) := by
    ext phase
    simp only [mem_filter,mem_univ,true_and,pathResidueSelection,ne_eq,Fin.ext_iff]
    rfl
  rw [selections]
  exact two_path_residues r

/-- Each consecutive pair of path vertices is selected in exactly one
of the three phases. -/
theorem pathResidueSelection_edge_count {n : ℕ} {x y : Fin n} (next : x.val+1 = y.val) :
    ((univ : Finset (Fin 3)).filter (fun phase =>
      x ∈ pathResidueSelection n phase ∧ y ∈ pathResidueSelection n phase)).card = 1 := by
  let r : Fin 3 := ⟨x.val % 3,by omega⟩
  let s : Fin 3 := ⟨y.val % 3,by omega⟩
  have different : r ≠ s := by
    intro eq
    have vals := congrArg Fin.val eq
    change x.val % 3 = y.val % 3 at vals
    omega
  have selections :
      ((univ : Finset (Fin 3)).filter (fun phase =>
        x ∈ pathResidueSelection n phase ∧ y ∈ pathResidueSelection n phase)) =
        univ.filter (fun phase => r ≠ phase ∧ s ≠ phase) := by
    ext phase
    simp only [mem_filter,mem_univ,true_and,pathResidueSelection,ne_eq,Fin.ext_iff]
    rfl
  rw [selections]
  exact one_path_edge_residue r s different

/-- A path mask never keeps three consecutive positions. -/
theorem pathResidueSelection_no_triple {n : ℕ} (phase : Fin 3) {x y z : Fin n}
    (xy : x.val+1 = y.val) (yz : y.val+1 = z.val)
    (onX : x ∈ pathResidueSelection n phase) (onY : y ∈ pathResidueSelection n phase)
    (onZ : z ∈ pathResidueSelection n phase) : False := by
  simp only [pathResidueSelection,mem_filter,mem_univ,true_and] at onX onY onZ
  omega

/-- The template on seven vertices has one run of length three and one
of length two. The central vertex of the long run is the sole pivot. -/
def sevenCycleSelection (phase : Fin 7) : Finset (Fin 7) :=
  cycleRotatedSelection ({0,1,2,4,5} : Finset (Fin 7)) phase

def sevenCycleSelectionPivot (phase : Fin 7) : Fin 7 := 1+phase

theorem sevenCycleSelection_card (phase : Fin 7) : (sevenCycleSelection phase).card = 5 := by
  rw [sevenCycleSelection,cycleRotatedSelection_card]
  decide

theorem sevenCycleSelection_pivot (phase : Fin 7) : sevenCycleSelectionPivot phase ∈ sevenCycleSelection phase := by
  simp [sevenCycleSelection,sevenCycleSelectionPivot]

theorem sevenCycleSelection_edge_count (x : Fin 7) :
    ((univ : Finset (Fin 7)).filter (fun phase =>
      x ∈ sevenCycleSelection phase ∧ x+1 ∈ sevenCycleSelection phase)).card = 3 := by
  rw [show ((univ : Finset (Fin 7)).filter (fun phase =>
      x ∈ sevenCycleSelection phase ∧ x+1 ∈ sevenCycleSelection phase)) =
    (univ.filter (fun phase => x ∈ cycleRotatedSelection ({0,1,2,4,5} : Finset (Fin 7)) phase ∧
      x+1 ∈ cycleRotatedSelection ({0,1,2,4,5} : Finset (Fin 7)) phase)) from rfl,
    cycleRotatedSelection_edge_count]
  decide +kernel

/-- Only the designated pivot can have two selected neighbors. -/
theorem sevenCycleSelection_unique_pivot :
    ∀ phase x y z : Fin 7, x ∈ sevenCycleSelection phase → y ∈ sevenCycleSelection phase →
      z ∈ sevenCycleSelection phase → (cycleGraph 7).Adj x y → (cycleGraph 7).Adj x z →
      y ≠ z → x = sevenCycleSelectionPivot phase := by
  decide +kernel

end OnlineReachabilityPreservers
