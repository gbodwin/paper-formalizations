import Mathlib.Data.Fin.Tuple.Basic
import OnlineReachabilityPreservers.CyclicIntersections

/-! Lifting short bridges after disjoint order-preserving path splits. -/

namespace OnlineReachabilityPreservers

variable {V I J : Type*} [DecidableEq V]

local notation "ListBefore" => SourceAudit.BeforeIn

private def bridgeSlots {pieces : J → List V} {k : ℕ} (b : Bridge (ListBefore pieces) k) : Fin (k+2) → J :=
  Fin.snoc b.arc b.river

private theorem bridgeSlots_injective {pieces : J → List V} {k : ℕ} (b : Bridge (ListBefore pieces) k) :
    Function.Injective (bridgeSlots b) := by
  intro a c eq
  refine Fin.lastCases (motive := fun a => bridgeSlots b a = bridgeSlots b c → a = c) ?_ ?_ a eq
  · intro eq
    refine Fin.lastCases (motive := fun c => bridgeSlots b (Fin.last (k+1)) = bridgeSlots b c → _ = c) ?_ ?_ c eq
    · exact fun _ => rfl
    · intro d equal
      exact (b.river_ne_arc d (by simpa only [bridgeSlots, Fin.snoc_last, Fin.snoc_castSucc] using equal)).elim
  · intro d eq
    refine Fin.lastCases (motive := fun c => bridgeSlots b d.castSucc = bridgeSlots b c → d.castSucc = c) ?_ ?_ c eq
    · intro equal
      exact (b.river_ne_arc d (by simpa only [bridgeSlots, Fin.snoc_last, Fin.snoc_castSucc] using equal.symm)).elim
    · intro e equal
      exact congrArg Fin.castSucc (b.distinctArcs (by simpa only [bridgeSlots, Fin.snoc_castSucc] using equal))

private theorem cycleNext_castSucc {k : ℕ} (i : Fin (k+1)) :
    (i.castSucc : Fin (k+2)) + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one, Fin.val_castSucc, Fin.val_succ]
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

private theorem cycleNext_last (k : ℕ) : (Fin.last (k+1) : Fin (k+2)) + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one, Fin.val_last, Fin.val_zero]
  exact Nat.mod_self _

private theorem bridgeSlots_corners {paths : I → List V} {pieces : J → List V}
    {k : ℕ} (b : Bridge (ListBefore pieces) k) (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (i : Fin (k+2)) : b.vertex i ∈ paths (parent (bridgeSlots b i)) ∧
      b.vertex (i+1) ∈ paths (parent (bridgeSlots b i)) := by
  refine Fin.lastCases (motive := fun i => b.vertex i ∈ paths (parent (bridgeSlots b i)) ∧
    b.vertex (i+1) ∈ paths (parent (bridgeSlots b i))) ?_ ?_ i
  · rw [bridgeSlots, Fin.snoc_last, cycleNext_last]
    exact ⟨(steps b.riverStep).2.1, (steps b.riverStep).1⟩
  · intro j
    rw [bridgeSlots, Fin.snoc_castSucc, cycleNext_castSucc]
    exact ⟨(steps (b.arcStep j)).1, (steps (b.arcStep j)).2.1⟩

private theorem cycleNext_ne {k : ℕ} (i : Fin (k+2)) : i ≠ i+1 := by
  refine Fin.lastCases (motive := fun i : Fin (k+2) => i ≠ i+1) ?_ ?_ i
  · rw [cycleNext_last]
    exact fun h => by have zero := congrArg Fin.val h; simp at zero
  · intro j
    rw [cycleNext_castSucc]
    exact fun h => by have equal := congrArg Fin.val h; simp at equal

private theorem cyclicNear {k : ℕ} (short : k ≤ 3) {i j : Fin (k+2)} (different : i ≠ j) :
    j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1 := by
  interval_cases k <;> fin_cases i <;> fin_cases j <;> first | contradiction | decide


private theorem cyclicNeighbors {k : ℕ} (short : k ≤ 1) {i j : Fin (k+2)} (different : i ≠ j) :
    j = i+1 ∨ i = j+1 := by
  interval_cases k <;> fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem bridgeSlots_parent_near {paths : I → List V} {pieces : J → List V} {k : ℕ}
    (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (noParallel : 2 ≤ k → ∀ {a b x y}, a ≠ b → ListBefore paths a x y → ListBefore paths b x y → False)
    (together : 2 ≤ k → ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (b : Bridge (ListBefore pieces) k) :
    (∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b (i+1))) ∧
    (2 ≤ k → ∀ i, i ≠ (i+1)+1 → parent (bridgeSlots b i) ≠ parent (bridgeSlots b ((i+1)+1))) := by
  let slots := bridgeSlots b
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have meetProjected := bridgeSlots_corners b parent (fun {_ _ _} h => steps h)
  have uniqueSlots := bridgeSlots_injective b
  have neighbors (i : Fin (k+2)) : parent (slots i) ≠ parent (slots (i+1)) := by
    intro same
    have piecesApart : slots i ≠ slots (i+1) := fun eq => cycleNext_ne i (uniqueSlots eq)
    exact disjoint piecesApart same (meet i).2 (meet (i+1)).1
  have nextPair (large : 2 ≤ k) (i : Fin (k+2)) (apart : i ≠ (i+1)+1) : parent (slots i) ≠ parent (slots ((i+1)+1)) := by
    let j := i+1
    let l := j+1
    intro same
    have partsApart : slots i ≠ slots l := fun eq => apart (uniqueSlots eq)
    have cornersApart : b.vertex j ≠ b.vertex l := fun eq => cycleNext_ne j (b.distinctVertices eq)
    have left : b.vertex j ∈ pieces (slots i) := (meet i).2
    have right : b.vertex l ∈ pieces (slots l) := (meet l).1
    have oldRight : b.vertex l ∈ paths (parent (slots i)) := same.symm ▸ (meetProjected l).1
    rcases listBefore_total (meetProjected i).2 oldRight cornersApart with old | old <;>
      rcases listBefore_total (meet j).1 (meet j).2 cornersApart with current | current
    · exact noParallel large (neighbors i) old (steps current)
    · exact partsApart (together large same (neighbors i) old current left right)
    · have reverseParent : parent (slots l) ≠ parent (slots j) := same ▸ neighbors i
      exact partsApart (together large same.symm reverseParent (same ▸ old) current right left).symm
    · exact noParallel large (neighbors i) old (steps current)
  exact ⟨neighbors,nextPair⟩

private abbrev liftBridgeOfInjectiveSlots {paths : I → List V} {pieces : J → List V} {k : ℕ}
    (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (b : Bridge (ListBefore pieces) k)
    (parentInjective : Function.Injective (parent ∘ bridgeSlots b)) : Bridge (ListBefore paths) k := by
  let slots := bridgeSlots b
  refine ⟨b.vertex, parent ∘ b.arc, parent b.river, b.distinctVertices,
    ?_, ?_, steps b.riverStep, fun i => steps (b.arcStep i)⟩
  · intro i j equal
    have matchSlots : (i.castSucc : Fin (k+2)) = j.castSucc := parentInjective (by
      simpa only [Function.comp_apply, slots, bridgeSlots, Fin.snoc_castSucc] using equal)
    exact Fin.ext (congrArg (fun i : Fin (k+2) => i.val) matchSlots)
  · intro i equal
    have matchSlots : (Fin.last (k+1) : Fin (k+2)) = i.castSucc := parentInjective (by
      simpa only [Function.comp_apply, slots, bridgeSlots, Fin.snoc_castSucc, Fin.snoc_last] using equal)
    have same := congrArg Fin.val matchSlots
    simp only [Fin.val_last, Fin.val_castSucc] at same
    have bound := i.isLt
    omega

/-- Around a bridge of size at most five, any two edges are neighbors or
have one intervening edge. Mirrored cuts keep their parent paths distinct. -/
def listBridge_after_opposite_safe_split_through_five {paths : I → List V} {pieces : J → List V} {k : ℕ}
    (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (noParallel : 2 ≤ k → ∀ {a b x y}, a ≠ b → ListBefore paths a x y → ListBefore paths b x y → False)
    (together : 2 ≤ k → ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (short : k ≤ 3) (b : Bridge (ListBefore pieces) k) : Bridge (ListBefore paths) k := by
  let slots := bridgeSlots b
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun h {_ _ _ _} => noParallel h) (fun h {_ _ _ _ _} => together h) b
  have neighbors := nearby.1
  have nextPair := nearby.2
  have parentInjective : Function.Injective (parent ∘ slots) := by
    intro i j same
    by_contra! different
    change parent (slots i) = parent (slots j) at same
    by_cases small : k ≤ 1
    · rcases cyclicNeighbors small different with rfl | rfl
      · exact neighbors i same
      · exact neighbors j same.symm
    · have large : 2 ≤ k := by omega
      rcases cyclicNear short different with rfl | rfl | rfl | rfl
      · exact neighbors i same
      · exact neighbors j same.symm
      · exact nextPair large i different same
      · exact nextPair large j different.symm same.symm
  exact liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b parentInjective

private theorem cyclicNearSix (i j : Fin 6) (apart : i ≠ j) (nonopposite : j ≠ i+3) :
    j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1 := by
  revert i j
  decide

/-- A mirrored split into contiguous pieces lifts every six-bridge provided
all original full bridges through size three are excluded. -/
def listBridge_after_contiguous_opposite_safe_split_six {paths : I → List V} {pieces : J → List V}
    [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (free : BridgeFree (ListBefore paths) 3) (b : Bridge (ListBefore pieces) 4) : Bridge (ListBefore paths) 4 := by
  let s := bridgeSlots b
  let p (i : Fin 6) := parent (s i)
  let v := b.vertex
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have separatePieces {i j : Fin 6} (apart : i ≠ j) : s i ≠ s j :=
    fun eq => apart (bridgeSlots_injective b eq)
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint)
    (fun _ {_ _ _ _} diff one two => no_parallel_list_steps free.halfFree (by decide) diff one two)
    (fun _ {_ _ _ _ _} => together) b
  have neighbor := nearby.1
  have atTwo := nearby.2
  have near (i j : Fin 6) (apart : i ≠ j) (nonopposite : j ≠ i+3) : p i ≠ p j := by
    rcases cyclicNearSix i j apart nonopposite with rfl | rfl | rfl | rfl
    · exact neighbor _
    · exact (neighbor _).symm
    · exact atTwo (by decide) _ apart
    · exact (atTwo (by decide) _ apart.symm).symm
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : ListBefore paths (p 5) (v 0) (v 5) := steps b.riverStep
  have noThree (old : Bridge (ListBefore paths) 1) : False := (free (by decide)).false old
  have opposite0 : p 0 ≠ p 3 := by
    intro eq
    rcases separated (separatePieces (by decide : (0 : Fin 6) ≠ 3)) eq with first | last
    · exact noThree (threeListBridge (near 1 2 (by decide) (by decide))
        (near 0 1 (by decide) (by decide)) (near 0 2 (by decide) (by decide)) e1 e2
        (first (meet 0).2 (meet 3).1))
    · exact noThree (threeListBridge (near 0 5 (by decide) (by decide))
        (near 4 0 (by decide) (by decide)) (near 4 5 (by decide) (by decide))
        (last (meet 0).1 (meet 3).2) river e4)
  have opposite1 : p 1 ≠ p 4 := by
    intro eq
    rcases separated (separatePieces (by decide : (1 : Fin 6) ≠ 4)) eq with first | last
    · exact noThree (threeListBridge (near 2 3 (by decide) (by decide))
        (near 1 2 (by decide) (by decide)) (near 1 3 (by decide) (by decide)) e2 e3
        (first (meet 1).2 (meet 4).1))
    · exact noThree (threeListBridge (near 5 1 (by decide) (by decide))
        (near 0 5 (by decide) (by decide)) (near 0 1 (by decide) (by decide))
        river (last (meet 1).1 (meet 4).2) e0)
  have opposite2 : p 2 ≠ p 5 := by
    intro eq
    rcases separated (separatePieces (by decide : (2 : Fin 6) ≠ 5)) eq with first | last
    · exact noThree (threeListBridge (near 3 4 (by decide) (by decide))
        (near 2 3 (by decide) (by decide)) (near 2 4 (by decide) (by decide)) e3 e4
        (first (meet 2).2 (meet 5).1))
    · exact noThree (threeListBridge (near 0 1 (by decide) (by decide))
        (near 2 0 (by decide) (by decide)) (near 2 1 (by decide) (by decide)) e0 e1
        (last (meet 2).1 (meet 5).2))
  have parentInjective : Function.Injective p := by
    intro i j same
    by_contra apart
    by_cases antipodal : j = i+3
    · subst j
      fin_cases i
      · exact opposite0 same
      · exact opposite1 same
      · exact opposite2 same
      · exact opposite0 same.symm
      · exact opposite1 same.symm
      · exact opposite2 same.symm
    · exact near i j apart antipodal same
  exact liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b parentInjective

/-- A split through cutoff four can keep opposite intersections in a common block. -/
def listBridge_after_opposite_safe_split {paths : I → List V} {pieces : J → List V}
    (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    {k : ℕ} (short : k ≤ 2)
    (noParallel : k = 2 → ∀ {a b x y}, a ≠ b → ListBefore paths a x y → ListBefore paths b x y → False)
    (together : k = 2 → ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (b : Bridge (ListBefore pieces) k) : Bridge (ListBefore paths) k := by
  exact listBridge_after_opposite_safe_split_through_five parent steps disjoint
    (fun lower => noParallel (Nat.le_antisymm short lower))
    (fun lower => together (Nat.le_antisymm short lower)) (short.trans (by decide)) b

/-- Split paths into vertex-disjoint pieces, preserving each piece's order.
If distinct parent paths meet at most once, a bridge through size four
has distinct parent paths for every arc and the river. -/
def listBridge_after_path_split {paths : I → List V} {pieces : J → List V}
    (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    {k : ℕ} (short : k ≤ 2)
    (unique : k = 2 → ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y) (b : Bridge (ListBefore pieces) k) : Bridge (ListBefore paths) k := by
  refine listBridge_after_opposite_safe_split parent steps disjoint short ?_ ?_ b
  · intro size a q x y apart xy parallel
    exact listBefore_ne xy (unique size apart xy.1 parallel.1 xy.2.1 parallel.2.1)
  · intro size i j q x y _ apart xy yx _ _
    have reversed := steps yx
    exact (listBefore_ne xy (unique size apart xy.1 reversed.2.1 xy.2.1 reversed.1)).elim

theorem BridgeFree.split_list_paths {paths : I → List V} {pieces : J → List V}
    (free : BridgeFree (ListBefore paths) 4) (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y) :
    BridgeFree (ListBefore pieces) 4 := by
  intro k hk
  exact ⟨fun b => (free hk).false (listBridge_after_path_split parent steps disjoint (by omega) (fun _ => unique) b)⟩

theorem HalfBridgeFree.split_list_paths [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (free : HalfBridgeFree (ListBefore paths) 4)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (unique : ∀ {a b x y}, a ≠ b → x ∈ paths a → x ∈ paths b → y ∈ paths a → y ∈ paths b → x = y) :
    HalfBridgeFree (ListBefore pieces) 4 := by
  intro k hk b earlier
  let old := listBridge_after_path_split parent steps disjoint (by omega) (fun _ => unique) b
  exact free hk old ((monotone earlier.le).lt_of_ne (old.river_ne_arc (Fin.last k)).symm)

/-- Through size three, disjoint order-preserving path splits work on
arbitrary locally ordered paths. -/
theorem BridgeFree.split_list_paths_short {paths : I → List V} {pieces : J → List V}
    {size : ℕ} (free : BridgeFree (ListBefore paths) size) (short : size ≤ 3) (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    BridgeFree (ListBefore pieces) size := by
  intro k hk
  exact ⟨fun b => (free hk).false (listBridge_after_path_split parent steps disjoint (by omega)
    (fun equal => (show False by omega).elim) b)⟩

/-- Retaining parent order also preserves the half exclusion through three. -/
theorem HalfBridgeFree.split_list_paths_short [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} {size : ℕ}
    (free : HalfBridgeFree (ListBefore paths) size) (short : size ≤ 3)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    HalfBridgeFree (ListBefore pieces) size := by
  intro k hk b earlier
  let old := listBridge_after_path_split parent steps disjoint (by omega) (fun equal => (show False by omega).elim) b
  exact free hk old ((monotone earlier.le).lt_of_ne (old.river_ne_arc (Fin.last k)).symm)

theorem BridgeFree.split_list_paths_three {paths : I → List V} {pieces : J → List V}
    (free : BridgeFree (ListBefore paths) 3) (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    BridgeFree (ListBefore pieces) 3 :=
  free.split_list_paths_short le_rfl parent steps disjoint

theorem HalfBridgeFree.split_list_paths_three [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (free : HalfBridgeFree (ListBefore paths) 3)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False) :
    HalfBridgeFree (ListBefore pieces) 3 :=
  free.split_list_paths_short le_rfl parent monotone steps disjoint


section Seven

/-- Two retained comparisons on different parents cannot return across
distinct pieces in the opposite direction to their common parent. -/
def NoCrossedTwoStepReturn (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃x y z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x →
    ListBefore pieces a x z → ListBefore pieces c z y → False

private abbrev sevenNearby (i j : Fin 7) : Prop :=
  j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1

private theorem seven_near_or_three (i j : Fin 7) (apart : i ≠ j) :
    sevenNearby i j ∨ j = i+3 ∨ i = j+3 := by
  unfold sevenNearby
  revert i j
  decide

private theorem injective_four_tuple {T : Type*} {a b c d : T}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → T) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all

private theorem forbid_four_steps {paths : I → List V} (free : BridgeFree (ListBefore paths) 4)
    (v : Fin 4 → V) (a : Fin 4 → I) (distinctV : Function.Injective v)
    (distinctA : Function.Injective a)
    (e0 : ListBefore paths (a 0) (v 0) (v 1))
    (e1 : ListBefore paths (a 1) (v 1) (v 2))
    (e2 : ListBefore paths (a 2) (v 2) (v 3))
    (river : ListBefore paths (a 3) (v 0) (v 3)) : False := by
  apply (free (k := 2) (by decide)).false
  refine ⟨v, a ∘ Fin.castSucc, a 3, distinctV, distinctA.comp (Fin.castSucc_injective 3),
    ?_, river, ?_⟩
  · intro i equal
    have indices := distinctA equal
    have vals := congrArg Fin.val indices
    have bound := i.isLt
    simp only [Fin.val_castSucc] at vals
    omega
  · intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

/-- Under the one-step and two-step return tests, contiguous disjoint
pieces of full-four-free parents lift any seven-bridge to its parents. -/
def listBridge_after_contiguous_opposite_safe_split_seven {paths : I → List V} {pieces : J → List V}
    [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (ordered : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 4) (b : Bridge (ListBefore pieces) 5) :
    Bridge (ListBefore paths) 5 := by
  let s := bridgeSlots b
  let p (i : Fin 7) := parent (s i)
  let v := b.vertex
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have splitDifferent {i j : Fin 7} (apart : i ≠ j) : s i ≠ s j :=
    fun eq => apart (bridgeSlots_injective b eq)
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint)
    (fun _ {_ _ _ _} different first second => no_parallel_list_steps free.halfFree (by decide) different first second)
    (fun _ {_ _ _ _ _} => together) b
  have near (i j : Fin 7) (h : sevenNearby i j) : p i ≠ p j := by
    rcases h with rfl | rfl | rfl | rfl
    · exact nearby.1 i
    · exact (nearby.1 j).symm
    · exact nearby.2 (by decide) i (by revert i; decide)
    · exact (nearby.2 (by decide) j (by revert j; decide)).symm
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have e5 : ListBefore paths (p 5) (v 5) (v 6) := steps (b.arcStep 5)
  have river : ListBefore paths (p 6) (v 0) (v 6) := steps b.riverStep
  have noThree (old : Bridge (ListBefore paths) 1) : False := (free (by decide)).false old

  -- When the intervening two slots are forward arcs, a repeated parent
  -- yields either a size-three bridge or a crossed two-step return.
  have no03 : p 0 ≠ p 3 := by
    intro equal
    have apart := splitDifferent (by decide : (0 : Fin 7) ≠ 3)
    rcases ordered apart equal with earlier | later
    · exact noThree (threeListBridge (near 1 2 (by decide))
        (near 0 1 (by decide)) (near 0 2 (by decide)) e1 e2 (earlier (meet 0).2 (meet 3).1))
    · exact noTwo apart equal (near 0 1 (by decide)) (near 0 2 (by decide))
        (near 1 2 (by decide)) (meet 0).2 (meet 3).1 (later (meet 0).2 (meet 3).1)
        (b.arcStep 1) (b.arcStep 2)
  have no14 : p 1 ≠ p 4 := by
    intro equal
    have apart := splitDifferent (by decide : (1 : Fin 7) ≠ 4)
    rcases ordered apart equal with earlier | later
    · exact noThree (threeListBridge (near 2 3 (by decide))
        (near 1 2 (by decide)) (near 1 3 (by decide)) e2 e3 (earlier (meet 1).2 (meet 4).1))
    · exact noTwo apart equal (near 1 2 (by decide)) (near 1 3 (by decide))
        (near 2 3 (by decide)) (meet 1).2 (meet 4).1 (later (meet 1).2 (meet 4).1)
        (b.arcStep 2) (b.arcStep 3)
  have no25 : p 2 ≠ p 5 := by
    intro equal
    have apart := splitDifferent (by decide : (2 : Fin 7) ≠ 5)
    rcases ordered apart equal with earlier | later
    · exact noThree (threeListBridge (near 3 4 (by decide))
        (near 2 3 (by decide)) (near 2 4 (by decide)) e3 e4 (earlier (meet 2).2 (meet 5).1))
    · exact noTwo apart equal (near 2 3 (by decide)) (near 2 4 (by decide))
        (near 3 4 (by decide)) (meet 2).2 (meet 5).1 (later (meet 2).2 (meet 5).1)
        (b.arcStep 3) (b.arcStep 4)

  -- A gap containing the river gives a size-three bridge in either order.
  have no04 : p 0 ≠ p 4 := by
    intro equal
    rcases ordered (splitDifferent (by decide : (0 : Fin 7) ≠ 4)) equal with earlier | later
    · exact noThree (threeListBridge (near 0 5 (by decide))
        (near 6 0 (by decide)) (near 6 5 (by decide)) (earlier (meet 0).1 (meet 4).2) e5 river)
    · exact noThree (threeListBridge (near 0 6 (by decide))
        (near 5 0 (by decide)) (near 5 6 (by decide)) (later (meet 0).1 (meet 4).2) river e5)
  have no15 : p 1 ≠ p 5 := by
    intro equal
    rcases ordered (splitDifferent (by decide : (1 : Fin 7) ≠ 5)) equal with earlier | later
    · exact noThree (threeListBridge (near 0 1 (by decide))
        (near 6 0 (by decide)) (near 6 1 (by decide)) e0 (earlier (meet 1).1 (meet 5).2) river)
    · exact noThree (threeListBridge (near 6 1 (by decide))
        (near 0 6 (by decide)) (near 0 1 (by decide)) river (later (meet 1).1 (meet 5).2) e0)

  -- If the river's parent repeats, one side gives the shorter bridge.
  have no26 : p 2 ≠ p 6 := by
    intro equal
    rcases ordered (splitDifferent (by decide : (2 : Fin 7) ≠ 6)) equal with earlier | later
    · have lastDifferent : p 5 ≠ p 2 := fun eq => near 5 6 (by decide) (eq.trans equal)
      exact forbid_four_steps free (v ∘ ![3,4,5,6]) ![p 3,p 4,p 5,p 2]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 3 4 (by decide)) (near 3 5 (by decide)) (near 3 2 (by decide))
          (near 4 5 (by decide)) (near 4 2 (by decide)) lastDifferent)
        e3 e4 e5 (earlier (meet 2).2 (meet 6).1)
    · exact noThree (threeListBridge (near 0 1 (by decide))
        (near 2 0 (by decide)) (near 2 1 (by decide)) e0 e1 (later (meet 2).1 (meet 6).2))
  have no36 : p 3 ≠ p 6 := by
    intro equal
    rcases ordered (splitDifferent (by decide : (3 : Fin 7) ≠ 6)) equal with earlier | later
    · exact noThree (threeListBridge (near 4 5 (by decide))
        (near 3 4 (by decide)) (near 3 5 (by decide)) e4 e5 (earlier (meet 3).2 (meet 6).1))
    · have firstDifferent : p 0 ≠ p 3 := fun eq => near 0 6 (by decide) (eq.trans equal)
      exact forbid_four_steps free (v ∘ ![0,1,2,3]) ![p 0,p 1,p 2,p 3]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 0 1 (by decide)) (near 0 2 (by decide)) firstDifferent
          (near 1 2 (by decide)) (near 1 3 (by decide)) (near 2 3 (by decide)))
        e0 e1 e2 (later (meet 3).1 (meet 6).2)

  have distanceThree (i : Fin 7) : p i ≠ p (i+3) := by
    fin_cases i
    exacts [no03, no14, no25, no36, no04.symm, no15.symm, no26.symm]
  have parentInjective : Function.Injective p := by
    intro i j same
    by_contra apart
    rcases seven_near_or_three i j apart with close | rfl | rfl
    · exact near i j close same
    · exact distanceThree i same
    · exact distanceThree j same.symm
  exact liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b parentInjective

/-- Contiguous disjoint pieces preserve full exclusion through seven
when every opposite step stays on one piece and the two-step test holds. -/
theorem fullBridgeFree_of_contiguous_split_seven {paths : I → List V} {pieces : J → List V}
    [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (ordered : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 7) : BridgeFree (ListBefore pieces) 7 := by
  intro d cutoff
  refine ⟨fun b => ?_⟩
  have three : BridgeFree (ListBefore paths) 3 := fun _ h => free (h.trans (by decide))
  have four : BridgeFree (ListBefore paths) 4 := fun _ h => free (h.trans (by decide))
  by_cases short : d ≤ 3
  · exact (free cutoff).false (listBridge_after_opposite_safe_split_through_five parent
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
      (fun _ {_ _ _ _} different first second =>
        no_parallel_list_steps free.halfFree (by decide) different first second)
      (fun _ {_ _ _ _ _} => together) short b)
  · have remaining : d = 4 ∨ d = 5 := by omega
    rcases remaining with rfl | rfl
    · exact (free cutoff).false (listBridge_after_contiguous_opposite_safe_split_six parent
        (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
        (fun {_ _} => ordered) three b)
    · exact (free cutoff).false (listBridge_after_contiguous_opposite_safe_split_seven parent
        (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
        (fun {_ _} => ordered) noTwo four b)

end Seven


section Interleaved

private theorem bridgeSlots_forward_or_river {pieces : J → List V} {k : ℕ}
    (b : Bridge (ListBefore pieces) k) (i : Fin (k+2)) :
    ListBefore pieces (bridgeSlots b i) (b.vertex i) (b.vertex (i+1)) ∨
      i = Fin.last (k+1) ∧ ListBefore pieces (bridgeSlots b i) (b.vertex (i+1)) (b.vertex i) := by
  refine Fin.lastCases (motive := fun i =>
    ListBefore pieces (bridgeSlots b i) (b.vertex i) (b.vertex (i+1)) ∨
      i = Fin.last (k+1) ∧ ListBefore pieces (bridgeSlots b i) (b.vertex (i+1)) (b.vertex i)) ?_ ?_ i
  · right
    refine ⟨rfl, ?_⟩
    rw [bridgeSlots, Fin.snoc_last, cycleNext_last]
    exact b.riverStep
  · intro j
    left
    rw [bridgeSlots, Fin.snoc_castSucc, cycleNext_castSucc]
    exact b.arcStep j

private theorem fin_one_add_one {k : ℕ} (lower : 4 ≤ k) :
    (1 : Fin (k+2)) + 1 = Fin.ofNat (k+2) 2 := by
  apply Fin.ext
  change (1 % (k+2) + 1 % (k+2)) % (k+2) = 2 % (k+2)
  rw [Nat.mod_eq_of_lt (show 1 < k+2 by omega)]

private theorem fin_two_add_one {k : ℕ} (lower : 4 ≤ k) :
    Fin.ofNat (k+2) 2 + 1 = Fin.ofNat (k+2) 3 := by
  apply Fin.ext
  change (2 % (k+2) + 1 % (k+2)) % (k+2) = 3 % (k+2)
  rw [Nat.mod_eq_of_lt (show 1 < k+2 by omega), Nat.mod_eq_of_lt (show 2 < k+2 by omega)]

private theorem short_cycle_self_apart {k : ℕ} (lower : 4 ≤ k) (i : Fin (k+2)) :
    i ≠ (i+1)+1 ∧ i ≠ ((i+1)+1)+1 := by
  constructor
  · intro same
    have equal : (0 : Fin (k+2)) = Fin.ofNat (k+2) 2 := add_left_cancel (a := i) (by
      simpa only [add_zero, add_assoc, fin_one_add_one lower] using same)
    have vals := congrArg Fin.val equal
    change 0 = 2 % (k+2) at vals
    rw [Nat.mod_eq_of_lt (by omega)] at vals
    omega
  · intro same
    have equal : (0 : Fin (k+2)) = Fin.ofNat (k+2) 3 := add_left_cancel (a := i) (by
      simpa only [add_zero, add_assoc, fin_one_add_one lower, fin_two_add_one lower] using same)
    have vals := congrArg Fin.val equal
    change 0 = 3 % (k+2) at vals
    rw [Nat.mod_eq_of_lt (by omega)] at vals
    omega

private theorem eq_advance_small {k : ℕ} {a b : Fin (k+2)} {d : ℕ} (fit : d < k+2)
    (vals : a.val+d = b.val ∨ a.val+d = b.val+(k+2)) :
    a + Fin.ofNat (k+2) d = b := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  rcases vals with noWrap | wrap
  · rw [noWrap, Nat.mod_eq_of_lt b.isLt]
  · rw [wrap, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

private theorem short_cycle_pair_near {k : ℕ} (lower : 4 ≤ k) (upper : k ≤ 5)
    (i j : Fin (k+2)) (different : i ≠ j) :
    j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1 ∨
      j = ((i+1)+1)+1 ∨ i = ((j+1)+1)+1 := by
  revert i j
  interval_cases k <;> decide

private theorem bridgeSlots_return_of_repeated_parent
    {paths : I → List V} {pieces : J → List V} {k : ℕ} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (free : BridgeFree (ListBefore paths) 3) (lower : 4 ≤ k)
    (b : Bridge (ListBefore pieces) k)
    (adjacent : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b (i+1)))
    (atTwo : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b ((i+1)+1)))
    (i : Fin (k+2))
    (same : parent (bridgeSlots b i) = parent (bridgeSlots b (((i+1)+1)+1))) :
    let j := i+1
    let l := j+1
    let m := l+1
    ListBefore paths (parent (bridgeSlots b i)) (b.vertex m) (b.vertex j) ∧
      ListBefore pieces (bridgeSlots b j) (b.vertex j) (b.vertex l) ∧
      ListBefore pieces (bridgeSlots b l) (b.vertex l) (b.vertex m) := by
  let s := bridgeSlots b
  let p := parent ∘ s
  let v := b.vertex
  let j := i+1
  let l := j+1
  let m := l+1
  change p i = p m at same
  have oldMeet := bridgeSlots_corners b parent (fun {_ _ _} => steps)
  have cornerApart : v j ≠ v m :=
    fun eq => (short_cycle_self_apart lower j).1 (b.distinctVertices eq)
  have toCommon : v m ∈ paths (p i) := same.symm ▸ (oldMeet m).1
  have ij : p i ≠ p j := adjacent i
  have il : p i ≠ p l := atTwo i
  have jl : p j ≠ p l := adjacent j
  have noThree (old : Bridge (ListBefore paths) 1) : False := (free (by decide)).false old
  rcases listBefore_total (oldMeet i).2 toCommon cornerApart with agrees | backwards <;>
    rcases bridgeSlots_forward_or_river b j with first | ⟨firstRiver, first⟩ <;>
    rcases bridgeSlots_forward_or_river b l with second | ⟨secondRiver, second⟩
  · exact (noThree (threeListBridge jl ij il (steps first) (steps second) agrees)).elim
  · exact (noThree (threeListBridge il ij.symm jl agrees (steps second) (steps first))).elim
  · exact (noThree (threeListBridge ij.symm jl.symm il.symm (steps first) agrees (steps second))).elim
  · exact (cycleNext_ne j (firstRiver.trans secondRiver.symm)).elim
  · exact ⟨backwards,first,second⟩
  · exact (noThree (threeListBridge ij il.symm jl.symm backwards (steps first) (steps second))).elim
  · exact (noThree (threeListBridge il.symm jl ij.symm (steps second) backwards (steps first))).elim
  · exact (cycleNext_ne j (firstRiver.trans secondRiver.symm)).elim

private theorem bridgeSlots_parent_distinct_through_three
    {paths : I → List V} {pieces : J → List V}
    {k : ℕ} [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 3) (lower : 4 ≤ k)
    (b : Bridge (ListBefore pieces) k) :
    let p := parent ∘ bridgeSlots b
    (∀ i, p i ≠ p (i+1)) ∧
      (∀ i, p i ≠ p ((i+1)+1)) ∧
      (∀ i, p i ≠ p (((i+1)+1)+1)) := by
  have noParallel {a c : I} {x y : V} (different : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps free.halfFree (by decide) different first second
  let s := bridgeSlots b
  let p (i : Fin (k+2)) := parent (s i)
  let v := b.vertex
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have near := bridgeSlots_parent_near parent (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
    (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  have spacing := short_cycle_self_apart lower
  have atTwo (i : Fin (k+2)) : p i ≠ p ((i+1)+1) :=
    near.2 (by omega) i (spacing i).1
  have atThree (i : Fin (k+2)) : p i ≠ p (((i+1)+1)+1) := by
    intro same
    let m := ((i+1)+1)+1
    have separate : s i ≠ s m :=
      fun eq => (spacing i).2 (bridgeSlots_injective b eq)
    obtain ⟨backwards,first,second⟩ :=
      bridgeSlots_return_of_repeated_parent parent (fun {_ _ _} => steps) free lower b near.1 atTwo i same
    exact noTwo separate same (near.1 i) (atTwo i) (near.1 (i+1))
      (meet i).2 (meet m).1 backwards first second
  exact ⟨near.1, atTwo, atThree⟩

private theorem cyclic_parent_injective_through_seven {k : ℕ} {p : Fin (k+2) → I}
    (lower : 4 ≤ k) (upper : k ≤ 5) (one : ∀ i, p i ≠ p (i+1))
    (two : ∀ i, p i ≠ p ((i+1)+1)) (three : ∀ i, p i ≠ p (((i+1)+1)+1)) :
    Function.Injective p := by
  intro i j equal
  by_contra apart
  rcases short_cycle_pair_near lower upper i j apart with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one i equal
  · exact one j equal.symm
  · exact two i equal
  · exact two j equal.symm
  · exact three i equal
  · exact three j equal.symm

/-- One-step and two-step crossed returns control every repeated parent
in a bridge through size seven, including when the pieces interleave. -/
def listBridge_after_opposite_and_two_step_safe_split {paths : I → List V} {pieces : J → List V}
    {k : ℕ} [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 3) (short : k ≤ 5) (b : Bridge (ListBefore pieces) k) :
    Bridge (ListBefore paths) k := by
  have noParallel {a c : I} {x y : V} (different : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps free.halfFree (by decide) different first second
  by_cases small : k ≤ 3
  · exact listBridge_after_opposite_safe_split_through_five parent
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel)
      (fun _ {_ _ _ _ _} => together) small b
  have lower : 4 ≤ k := by omega
  let p := parent ∘ bridgeSlots b
  obtain ⟨atOne, atTwo, atThree⟩ :=
    bridgeSlots_parent_distinct_through_three parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) noTwo free lower b
  have parentInjective := cyclic_parent_injective_through_seven lower short atOne atTwo atThree
  exact liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b parentInjective

/-- Full exclusion through seven survives a disjoint order-preserving
split with neither kind of crossed return. -/
theorem fullBridgeFree_of_opposite_and_two_step_safe_split {paths : I → List V} {pieces : J → List V}
    {cutoff : ℕ} [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) cutoff) (short : cutoff ≤ 7) :
    BridgeFree (ListBefore pieces) cutoff := by
  intro k size
  refine ⟨fun b => ?_⟩
  by_cases tiny : cutoff ≤ 2
  · exact (free size).false (listBridge_after_opposite_safe_split_through_five parent
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun h => by omega)
      (fun _ {_ _ _ _ _} => together) (by omega) b)
  · have three : BridgeFree (ListBefore paths) 3 := fun _ h => free (h.trans (by omega))
    exact (free size).false (listBridge_after_opposite_and_two_step_safe_split parent
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
      noTwo three (by omega) b)

end Interleaved

section Eight

/-- Three retained comparisons on distinct other parents cannot return
across a cut against the common parent's order. -/
def NoCrossedThreeStepReturn (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c d : J⦄ ⦃x y z w : V⦄, i ≠ j → parent i = parent j →
    Function.Injective (![parent a, parent c, parent d, parent i] : Fin 4 → I) →
    x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x →
    ListBefore pieces a x z → ListBefore pieces c z w → ListBefore pieces d w y → False

private def oppositeEight (i : Fin 8) : Fin 8 := (((i+1)+1)+1)+1

private theorem oppositeEight_spec : ∀ i : Fin 8,
    i ≠ oppositeEight i ∧ oppositeEight (oppositeEight i) = i := by
  unfold oppositeEight
  decide

private def eightGapAvoidsRiver (i : Fin 8) : Prop :=
  i+1 ≠ Fin.last 7 ∧ (i+1)+1 ≠ Fin.last 7 ∧ ((i+1)+1)+1 ≠ Fin.last 7

private theorem eight_gap_or_opposite : ∀ i : Fin 8,
    eightGapAvoidsRiver i ∨ eightGapAvoidsRiver (oppositeEight i) := by
  unfold eightGapAvoidsRiver oppositeEight
  decide

private theorem eight_pair_near_or_opposite : ∀ i j : Fin 8, i ≠ j →
    j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1 ∨
      j = ((i+1)+1)+1 ∨ i = ((j+1)+1)+1 ∨ j = oppositeEight i := by
  unfold oppositeEight
  decide

/-- Opposite slots of a size-eight bridge have a three-step gap
with no river. A repeated parent there contradicts full-four
exclusion or gives a crossed three-step return. -/
def listBridge_after_opposite_and_three_step_safe_split_eight
    {paths : I → List V} {pieces : J → List V} [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (noThree : NoCrossedThreeStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 4) (b : Bridge (ListBefore pieces) 6) :
    Bridge (ListBefore paths) 6 := by
  let s := bridgeSlots b
  let p := parent ∘ s
  let v := b.vertex
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have oldMeet := bridgeSlots_corners b parent (fun {_ _ _} => steps)
  have freeThree : BridgeFree (ListBefore paths) 3 := fun _ h => free (h.trans (by decide))
  obtain ⟨atOne, atTwo, atThree⟩ :=
    bridgeSlots_parent_distinct_through_three parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) noTwo freeThree (by decide) b
  have forward {i : Fin 8} (arc : i ≠ Fin.last 7) :
      ListBefore pieces (s i) (v i) (v (i+1)) :=
    (bridgeSlots_forward_or_river b i).resolve_right (fun h => arc h.1)
  have space := short_cycle_self_apart (k := 6) (by decide)
  have avoid (i : Fin 8) (gap : eightGapAvoidsRiver i) : p i ≠ p (oppositeEight i) := by
    let j := i+1
    let l := j+1
    let m := l+1
    let t := m+1
    intro same
    have apart : i ≠ t := (oppositeEight_spec i).1
    have different : s i ≠ s t := fun equal => apart (bridgeSlots_injective b equal)
    have distinctRows : Function.Injective (![p j, p l, p m, p i] : Fin 4 → I) :=
      injective_four_tuple (atOne j) (atTwo j) (atOne i).symm (atOne l) (atTwo i).symm (atThree i).symm
    have distinctCorners : Function.Injective (![v j, v l, v m, v t] : Fin 4 → V) :=
      injective_four_tuple
        (fun eq => cycleNext_ne j (b.distinctVertices eq))
        (fun eq => (space j).1 (b.distinctVertices eq))
        (fun eq => (space j).2 (b.distinctVertices eq))
        (fun eq => cycleNext_ne l (b.distinctVertices eq))
        (fun eq => (space l).1 (b.distinctVertices eq))
        (fun eq => cycleNext_ne m (b.distinctVertices eq))
    have first := forward gap.1
    have second := forward gap.2.1
    have last := forward gap.2.2
    have onParent : v t ∈ paths (p i) := same.symm ▸ (oldMeet t).1
    rcases listBefore_total (oldMeet i).2 onParent (fun eq => (space j).2 (b.distinctVertices eq)) with old | back
    · exact forbid_four_steps free _ _ distinctCorners distinctRows (steps first) (steps second) (steps last) old
    · exact noThree different same distinctRows (meet i).2 (meet t).1 back first second last
  have atFour (i : Fin 8) : p i ≠ p (oppositeEight i) := by
    rcases eight_gap_or_opposite i with first | second
    · exact avoid i first
    · intro same
      exact avoid (oppositeEight i) second (same.symm.trans (congrArg p (oppositeEight_spec i).2.symm))
  refine liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b ?_
  intro i j same
  by_contra different
  rcases eight_pair_near_or_opposite i j different with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact atOne i same
  · exact atOne j same.symm
  · exact atTwo i same
  · exact atTwo j same.symm
  · exact atThree i same
  · exact atThree j same.symm
  · exact atFour i same

/-- Returns of up to three steps suffice to preserve full exclusion
through eight on disjoint order-preserving pieces. -/
theorem fullBridgeFree_of_opposite_and_three_step_safe_split [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} {cutoff : ℕ} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (noThree : NoCrossedThreeStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) cutoff) (bound : cutoff ≤ 8) :
    BridgeFree (ListBefore pieces) cutoff := by
  by_cases below : cutoff ≤ 7
  · exact fullBridgeFree_of_opposite_and_two_step_safe_split parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) noTwo free below
  have exactCutoff : cutoff = 8 := by omega
  subst cutoff
  intro k size
  by_cases short : k ≤ 5
  · exact fullBridgeFree_of_opposite_and_two_step_safe_split (cutoff := 7) parent
      (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
      noTwo (fun _ h => free (h.trans (by decide))) le_rfl (by omega)
  have equal : k = 6 := by omega
  subst k
  refine ⟨fun bridge => (free size).false ?_⟩
  exact listBridge_after_opposite_and_three_step_safe_split_eight parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) noTwo noThree
    (fun _ h => free (h.trans (by decide))) bridge

end Eight

section Longer

private theorem repeated_parent_gap_bounds {k : ℕ} {T : Type*} (p : Fin (k+2) → T) (large : 6 ≤ k)
    (one : ∀ i, p i ≠ p (i+1)) (two : ∀ i, p i ≠ p ((i+1)+1))
    (three : ∀ i, p i ≠ p (((i+1)+1)+1))
    {a b : Fin (k+2)} (ordered : a < b) (equal : p a = p b) :
    4 ≤ b.val-a.val ∧ b.val-a.val ≤ k-2 := by
  have reject {x y : Fin (k+2)} {d : ℕ} (positive : 0 < d) (short : d ≤ 3)
      (start : p x = p y) (advance : x.val+d = y.val ∨ x.val+d = y.val+(k+2)) : False := by
    have located := eq_advance_small (show d < k+2 by omega) advance
    interval_cases d
    · exact one x (located.symm ▸ start)
    · have step : (x+1)+1 = y := by simpa only [add_assoc, fin_one_add_one (by omega : 4 ≤ k)] using located
      exact two x (step.symm ▸ start)
    · have step : ((x+1)+1)+1 = y := by
        calc
          ((x+1)+1)+1 = x + Fin.ofNat (k+2) 3 := by
            simp only [add_assoc, fin_one_add_one (by omega : 4 ≤ k), fin_two_add_one (by omega : 4 ≤ k)]
          _ = y := located
      exact three x (step.symm ▸ start)
  change a.val < b.val at ordered
  constructor
  · by_contra! short
    exact reject (d := b.val-a.val) (by omega) (by omega) equal (Or.inl (by omega))
  · by_contra! short
    exact reject (d := k+2-(b.val-a.val)) (by omega) (by omega) equal.symm (Or.inr (by omega))

/-- The endpoints of a short return on distinct other parents
stay in one piece of the common parent. -/
def NoCrossedParentReturnUpTo (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (radius : ℕ) : Prop :=
  ∀ ⦃i j : J⦄ {d : ℕ}, i ≠ j → parent i = parent j → d ≤ radius →
    ∀ (v : Fin (d+1) → V) (a : Fin d → J),
      (∀ t, parent i ≠ parent (a t)) → Function.Injective (parent ∘ a) →
      v 0 ∈ pieces i → v (Fin.last d) ∈ pieces j →
      ListBefore paths (parent i) (v (Fin.last d)) (v 0) →
      (∀ t, ListBefore pieces (a t) (v t.castSucc) (v t.succ)) → False

set_option maxHeartbeats 800000 in
/-- A closest repeated pair in the linear order of bridge slots has
only forward steps between it. The cyclic tests put the two slots
at least four steps apart in each circular direction. -/
def listBridge_after_short_parent_returns {paths : I → List V} {pieces : J → List V}
    {k cutoff : ℕ} [LinearOrder I] (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (mirror : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (noTwo : NoCrossedTwoStepReturn paths pieces parent)
    (noGap : NoCrossedParentReturnUpTo paths pieces parent (cutoff-5))
    (free : BridgeFree (ListBefore paths) cutoff) (large : 6 ≤ k)
    (bound : k+2 ≤ cutoff) (b : Bridge (ListBefore pieces) k) : Bridge (ListBefore paths) k := by
  classical
  refine liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b ?_
  let s := bridgeSlots b
  let p := parent ∘ s
  have freeThree : BridgeFree (ListBefore paths) 3 := fun _ h => free (h.trans (by omega))
  obtain ⟨one,two,three⟩ := bridgeSlots_parent_distinct_through_three parent
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => mirror)
    noTwo freeThree (by omega) b
  by_contra notInjective
  change ¬ Function.Injective p at notInjective
  let gap (d : ℕ) : Prop := ∃ i j : Fin (k+2), i < j ∧ j.val-i.val = d ∧ p i = p j
  have some : ∃ d, gap d := by
    unfold Function.Injective at notInjective
    push Not at notInjective
    obtain ⟨i,j,same,apart⟩ := notInjective
    rcases lt_or_gt_of_ne apart with left | right
    · exact ⟨_,i,j,left,rfl,same⟩
    · exact ⟨_,j,i,right,rfl,same.symm⟩
  let d := Nat.find some
  obtain ⟨i,j,ordered,exactDistance,same⟩ := Nat.find_spec some
  change j.val-i.val = d at exactDistance
  have limits := repeated_parent_gap_bounds p large one two three ordered same
  rw [exactDistance] at limits
  have orderedVals : i.val < j.val := ordered
  have shorterDistinct (a b : Fin (k+2)) (order : a < b) (short : b.val-a.val < d) : p a ≠ p b := by
    intro equal
    exact (Nat.find_min' some ⟨a,b,order,rfl,equal⟩).not_gt short
  let q := d-2
  have length : q+2 = d := by dsimp [q]; omega
  let position (t : Fin (q+2)) : Fin (k+2) := ⟨i.val+1+t.val,by
    have := t.isLt
    have := j.isLt
    omega⟩
  have posInj : Function.Injective position := by
    intro a b equal
    apply Fin.ext
    have vals := congrArg Fin.val equal
    change i.val+1+a.val = i.val+1+b.val at vals
    omega
  have startPosition : position 0 = i+1 := by
    symm
    exact eq_advance_small (d := 1) (by omega) (Or.inl rfl)
  have endPosition : position (Fin.last (q+1)) = j := by
    apply Fin.ext
    change i.val+1+(q+1) = j.val
    omega
  let v := b.vertex ∘ position
  let a (t : Fin (q+1)) := s (position t.castSucc)
  have along (t : Fin (q+1)) : ListBefore pieces (a t) (v t.castSucc) (v t.succ) := by
    let arc : Fin (k+1) := ⟨i.val+1+t.val,by
      have := t.isLt
      have := j.isLt
      omega⟩
    have first : position t.castSucc = arc.castSucc := Fin.ext rfl
    have last : position t.succ = arc.succ := Fin.ext (by simp only [position, arc, Fin.val_succ, add_assoc])
    simpa only [a,v,Function.comp_apply,first,last,s,bridgeSlots,Fin.snoc_castSucc] using b.arcStep arc
  have distinctFromParent (t : Fin (q+1)) : p i ≠ parent (a t) := by
    apply shorterDistinct
    · change i.val < i.val+1+t.val
      omega
    · change i.val+1+t.val-i.val < d
      have := t.isLt
      omega
  have rowInj : Function.Injective (parent ∘ a) := by
    intro t w equal
    by_contra different
    have separate {t w : Fin (q+1)} (order : t < w) :
        parent (a t) ≠ parent (a w) := by
      have earlier : t.val < w.val := order
      apply shorterDistinct
      · change i.val+1+t.val < i.val+1+w.val
        omega
      · change i.val+1+w.val-(i.val+1+t.val) < d
        have := w.isLt
        omega
    rcases lt_or_gt_of_ne different with h | h
    · exact separate h equal
    · exact separate h equal.symm
  have cornerInj : Function.Injective v := b.distinctVertices.comp posInj
  have rawCorners := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} step => step)
  have oldCorners := bridgeSlots_corners b parent (fun {_ _ _} => steps)
  have left : v 0 ∈ pieces (s i) := by simpa only [v,Function.comp_apply,startPosition,s,id_eq] using (rawCorners i).2
  have right : v (Fin.last (q+1)) ∈ pieces (s j) := by
    simpa only [v,Function.comp_apply,endPosition,s,id_eq] using (rawCorners j).1
  have oldLeft : v 0 ∈ paths (p i) := by
    simpa only [v,Function.comp_apply,startPosition,p,s] using (oldCorners i).2
  have oldRight : v (Fin.last (q+1)) ∈ paths (p i) := by
    have onJ : b.vertex j ∈ paths (p j) := (oldCorners j).1
    have onI : b.vertex j ∈ paths (p i) := same.symm ▸ onJ
    simpa only [v,Function.comp_apply,endPosition] using onI
  have differentCorners : v 0 ≠ v (Fin.last (q+1)) := by
    intro equal
    have vals := congrArg Fin.val (cornerInj equal)
    simp only [Fin.val_zero,Fin.val_last] at vals
    omega
  rcases listBefore_total oldLeft oldRight differentCorners with forward | backward
  · have smallBridge : Bridge (ListBefore paths) q :=
      ⟨v,parent ∘ a,p i,cornerInj,rowInj,distinctFromParent,forward,fun t => steps (along t)⟩
    exact (free (by omega)).false smallBridge
  · have differentPieces : s i ≠ s j := fun equal => ordered.ne (bridgeSlots_injective b equal)
    exact noGap differentPieces same (by omega) v a distinctFromParent rowInj left right backward along

/-- At every full cutoff at least seven, the return radius five
below the cutoff preserves full exclusion under a disjoint split. -/
theorem fullBridgeFree_of_short_parent_returns [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} {cutoff : ℕ} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (safe : NoCrossedParentReturnUpTo paths pieces parent (cutoff-5))
    (free : BridgeFree (ListBefore paths) cutoff) (large : 7 ≤ cutoff) :
    BridgeFree (ListBefore pieces) cutoff := by
  have mirror {i j q : J} {x y : V} (same : parent i = parent j) (other : parent i ≠ parent q)
      (forward : ListBefore paths (parent i) x y) (back : ListBefore pieces q y x)
      (left : x ∈ pieces i) (right : y ∈ pieces j) : i = j := by
    by_contra apart
    refine safe (d := 1) (fun equal => apart equal.symm) same.symm (by omega) ![y,x] ![q] ?_ ?_ right left (same ▸ forward) ?_
    · intro t
      fin_cases t
      exact same ▸ other
    · intro a b _
      exact Subsingleton.elim _ _
    · intro t
      fin_cases t
      exact back
  have noTwo : NoCrossedTwoStepReturn paths pieces parent := by
    intro i j a c x y z apart same otherA otherC different left right back first last
    refine safe (d := 2) apart same (by omega) ![x,z,y] ![a,c] ?_ ?_ left right back ?_
    · intro t
      fin_cases t
      · exact otherA
      · exact otherC
    · intro u v equal
      fin_cases u <;> fin_cases v <;> simp_all
    · intro t
      fin_cases t
      · exact first
      · exact last
  intro k bound
  refine ⟨fun b => (free bound).false ?_⟩
  by_cases short : k ≤ 5
  · exact listBridge_after_opposite_and_two_step_safe_split parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => mirror) noTwo
      (fun _ h => free (h.trans (by omega))) short b
  exact listBridge_after_short_parent_returns parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => mirror) noTwo safe free (by omega) bound b

end Longer

/-- A bridge uses a row as its river or as one of its arcs. -/
def Bridge.UsesRow {before : I → V → V → Prop} {k : ℕ} (b : Bridge before k) (r : I) : Prop :=
  b.river=r ∨ ∃ i, b.arc i=r

/-- Exclude crossed two-step returns when the common parent belongs to
a three-bridge in the original rows. -/
def NoCrossedTwoStepReturnWithThree (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃x y z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x →
    ListBefore pieces a x z → ListBefore pieces c z y →
    (∃ b : Bridge (ListBefore paths) 1, b.UsesRow (parent i)) → False

/-- An arc lies strictly inside the return interval, or the river
starts before that interval and ends strictly inside it. -/
def Bridge.UsesReturnInterval {paths : I → List V} (b : Bridge (ListBefore paths) 1)
    (row : I) (left right : V) : Prop :=
  (∃ i : Fin 2, b.arc i=row ∧ ListBefore paths row left (b.vertex i.castSucc) ∧
    ListBefore paths row (b.vertex i.succ) right) ∨
  (b.river=row ∧ ListBefore paths row (b.vertex 0) left ∧
    ListBefore paths row left (b.vertex 2) ∧ ListBefore paths row (b.vertex 2) right)

theorem Bridge.UsesReturnInterval.usesRow {paths : I → List V} {b : Bridge (ListBefore paths) 1}
    {row : I} {left right : V} (inside : b.UsesReturnInterval row left right) : b.UsesRow row := by
  rcases inside with ⟨i,owned,_,_⟩ | ⟨owned,_,_,_⟩
  · exact Or.inr ⟨i,owned⟩
  · exact Or.inl owned

/-- Exclude a crossed two-step return when its original comparison
interval is positioned against an arc or river of a full three-bridge. -/
def NoCrossedTwoStepReturnWithThreeInterval (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃x y z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x →
    ListBefore pieces a x z → ListBefore pieces c z y →
    (∃ b : Bridge (ListBefore paths) 1, b.UsesReturnInterval (parent i) y x) → False

/-- A backward repeat of opposite slots at cutoff six forces either
an arc contained in the two-step return interval or a river crossing
its left endpoint and ending inside it. -/
theorem HalfBridgeFree.split_list_paths_six_of_no_crossed_two_step_with_three_interval [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (free : HalfBridgeFree (ListBefore paths) 6)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (noTwo : NoCrossedTwoStepReturnWithThreeInterval paths pieces parent) : HalfBridgeFree (ListBefore pieces) 6 := by
  intro k small b earlier
  have noParallel {a c : I} {x y : V} (different : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps free (by decide) different first second
  by_cases short : k ≤ 3
  · let old := listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) short b
    exact free small old ((monotone earlier.le).lt_of_ne (old.river_ne_arc _).symm)
  have size : k = 4 := by omega
  subst k
  let s := bridgeSlots b
  let p (i : Fin 6) := parent (s i)
  let v := b.vertex
  have meet := bridgeSlots_corners b (paths := pieces) id (fun {_ _ _} h => h)
  have piecesApart {i j : Fin 6} (apart : i ≠ j) : s i ≠ s j :=
    fun eq => apart (bridgeSlots_injective b eq)
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
    (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  have near (i j : Fin 6) (apart : i ≠ j) (nonopposite : j ≠ i+3) : p i ≠ p j := by
    rcases cyclicNearSix i j apart nonopposite with rfl | rfl | rfl | rfl
    · exact nearby.1 _
    · exact (nearby.1 _).symm
    · exact nearby.2 (by decide) _ apart
    · exact (nearby.2 (by decide) _ apart.symm).symm
  have early : p 4 < p 5 := (monotone earlier.le).lt_of_ne (near 4 5 (by decide) (by decide))
  have forbid {a c r : I} {x y z : V} (ac : a ≠ c) (ra : r ≠ a) (rc : r ≠ c)
      (first : ListBefore paths a x y) (last : ListBefore paths c y z)
      (river : ListBefore paths r x z) (early : c < r) : False :=
    free (by decide) (threeListBridge ac ra rc first last river) early
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : ListBefore paths (p 5) (v 0) (v 5) := steps b.riverStep
  have opposite0 : p 0 ≠ p 3 := by
    intro same
    have apart := piecesApart (by decide : (0 : Fin 6) ≠ 3)
    rcases separated apart same with forward | backward
    · exact forbid (near 0 4 (by decide) (by decide)) (near 5 0 (by decide) (by decide))
        (near 5 4 (by decide) (by decide)) (forward (meet 0).1 (meet 3).2) e4 river early
    · let old := threeListBridge (near 0 5 (by decide) (by decide))
        (near 4 0 (by decide) (by decide)) (near 4 5 (by decide) (by decide))
        (backward (meet 0).1 (meet 3).2) river e4
      exact noTwo apart same (near 0 1 (by decide) (by decide)) (near 0 2 (by decide) (by decide))
        (near 1 2 (by decide) (by decide)) (meet 0).2 (meet 3).1 (backward (meet 0).2 (meet 3).1)
        (b.arcStep 1) (b.arcStep 2) ⟨old,Or.inl ⟨0,rfl,(show ListBefore paths (p 0) (v 3) (v 4) from same.symm ▸ e3),e0⟩⟩
  have opposite1 : p 1 ≠ p 4 := by
    intro same
    have apart := piecesApart (by decide : (1 : Fin 6) ≠ 4)
    rcases separated apart same with forward | backward
    · exact forbid (near 0 1 (by decide) (by decide)) (near 5 0 (by decide) (by decide))
        (near 5 1 (by decide) (by decide)) e0 (forward (meet 1).1 (meet 4).2) river (by rwa [same])
    · let old := threeListBridge (near 5 1 (by decide) (by decide))
        (near 0 5 (by decide) (by decide)) (near 0 1 (by decide) (by decide))
        river (backward (meet 1).1 (meet 4).2) e0
      exact noTwo apart same (near 1 2 (by decide) (by decide)) (near 1 3 (by decide) (by decide))
        (near 2 3 (by decide) (by decide)) (meet 1).2 (meet 4).1 (backward (meet 1).2 (meet 4).1)
        (b.arcStep 2) (b.arcStep 3) ⟨old,Or.inl ⟨1,rfl,(show ListBefore paths (p 1) (v 4) (v 5) from same.symm ▸ e4),e1⟩⟩
  have opposite2 : p 2 ≠ p 5 := by
    intro same
    have apart := piecesApart (by decide : (2 : Fin 6) ≠ 5)
    rcases separated apart same with forward | backward
    · exact forbid (near 3 4 (by decide) (by decide)) (near 2 3 (by decide) (by decide))
        (near 2 4 (by decide) (by decide)) e3 e4 (forward (meet 2).2 (meet 5).1) (by rwa [same])
    · let old := threeListBridge (near 0 1 (by decide) (by decide))
        (near 2 0 (by decide) (by decide)) (near 2 1 (by decide) (by decide))
        e0 e1 (backward (meet 2).1 (meet 5).2)
      exact noTwo apart same (near 2 3 (by decide) (by decide)) (near 2 4 (by decide) (by decide))
        (near 3 4 (by decide) (by decide)) (meet 2).2 (meet 5).1 (backward (meet 2).2 (meet 5).1)
        (b.arcStep 3) (b.arcStep 4)
        ⟨old,Or.inr ⟨rfl,(show ListBefore paths (p 2) (v 0) (v 5) from same.symm ▸ river),backward (meet 2).1 (meet 5).1,e2⟩⟩
  have injective : Function.Injective p := by
    intro i j same
    by_contra apart
    by_cases opposite : j = i+3
    · subst j
      fin_cases i
      · exact opposite0 same
      · exact opposite1 same
      · exact opposite2 same
      · exact opposite0 same.symm
      · exact opposite1 same.symm
      · exact opposite2 same.symm
    · exact near i j apart opposite same
  let old := liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b injective
  exact free small old early

/-- For half exclusion through six, a forward repeat of opposite slots
can be shortened while retaining the river and final row. A backward
repeat requires a crossed two-step return on a parent that also
occurs in an original full three-bridge. -/
theorem HalfBridgeFree.split_list_paths_six_of_no_crossed_two_step_with_three [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (free : HalfBridgeFree (ListBefore paths) 6)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (noTwo : NoCrossedTwoStepReturnWithThree paths pieces parent) : HalfBridgeFree (ListBefore pieces) 6 := by
  apply free.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent monotone
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
    (fun {_ _ _ _ _} => together) (fun {_ _} => separated)
  intro i j a c x y z apart same otherA otherC distinct left right reverse first last
  rintro ⟨b,h⟩
  exact noTwo apart same otherA otherC distinct left right reverse first last ⟨b,h.usesRow⟩

/-- Checking every crossed two-step return suffices for half-six exclusion. -/
theorem HalfBridgeFree.split_list_paths_six_of_no_crossed_two_step [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (free : HalfBridgeFree (ListBefore paths) 6)
    (parent : J → I) (monotone : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x))
    (noTwo : NoCrossedTwoStepReturn paths pieces parent) : HalfBridgeFree (ListBefore pieces) 6 := by
  apply free.split_list_paths_six_of_no_crossed_two_step_with_three parent monotone
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together)
    (fun {_ _} => separated)
  intro i j a c x y z apart same otherA otherC distinct left right reverse first last _
  exact noTwo apart same otherA otherC distinct left right reverse first last

/-- The crossed two-step return can extend along both endpoint pieces.
The two inner corners occur in reverse order on the repeated parent. -/
def NoExtendedCrossedTwoStepReturn (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃u x z y w : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    ListBefore pieces i u x → ListBefore pieces a x z → ListBefore pieces c z y →
    ListBefore pieces j y w → ListBefore paths (parent i) w u → False

/-- A river comparison lies strictly inside an arc comparison on the
same parent, with a return across the pieces at one end. -/
def NoNestedCrossedTwoStepReturn (paths : I → List V) (pieces : J → List V)
    (parent : J → I) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃u s t v z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    ListBefore pieces i u v → ListBefore pieces j s t →
    ListBefore paths (parent i) u s → ListBefore paths (parent i) t v →
    ((ListBefore pieces a s z ∧ ListBefore pieces c z u) ∨
      (ListBefore pieces a v z ∧ ListBefore pieces c z t)) → False

theorem NoCrossedTwoStepReturn.noExtendedOrNested {paths : I → List V} {pieces : J → List V}
    {parent : J → I} (none : NoCrossedTwoStepReturn paths pieces parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y) :
    NoExtendedCrossedTwoStepReturn paths pieces parent ∧
      NoNestedCrossedTwoStepReturn paths pieces parent := by
  constructor
  · intro i j a c u x z y w apart same otherA otherC different left first last right closes
    have before : ListBefore paths (parent i) u x := steps left
    have after : ListBefore paths (parent i) y w := same.symm ▸ steps right
    exact none apart same otherA otherC different left.2.1 right.1
      ⟨after.1, before.2.1, after.2.2.trans (closes.2.2.trans before.2.2)⟩ first last
  · intro i j a c u s t v z apart same otherA otherC different arc river starts stops short
    rcases short with ⟨first, last⟩ | ⟨first, last⟩
    · exact none apart.symm same.symm (same ▸ otherA) (same ▸ otherC) different
        river.1 arc.1 (same ▸ starts) first last
    · exact none apart same otherA otherC different arc.2.1 river.2.1 stops first last

/-- Measure each crossed two-step return in its parent's original order. -/
def CrossedTwoStepReturnOriginalSpanLE (paths : I → List V) (pieces : J → List V)
    (parent : J → I) (span : ℕ) : Prop :=
  ∀ ⦃i j a c : J⦄ ⦃x y z : V⦄, i ≠ j → parent i = parent j →
    parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
    x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x →
    ListBefore pieces a x z → ListBefore pieces c z y →
    (paths (parent i)).idxOf x - (paths (parent i)).idxOf y ≤ span

/-- With separated pieces, a backward span of two suffices.
Extending both arcs would require two intervening vertices. -/
theorem CrossedTwoStepReturnOriginalSpanLE.noExtendedOrNested {paths : I → List V} {pieces : J → List V}
    {parent : J → I} (short : CrossedTwoStepReturnOriginalSpanLE paths pieces parent 2)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → ListBefore paths (parent i) y x)) :
    NoExtendedCrossedTwoStepReturn paths pieces parent ∧
      NoNestedCrossedTwoStepReturn paths pieces parent := by
  constructor
  · intro i j a c u x z y w apart same otherA otherC different left first last right closes
    have before : ListBefore paths (parent i) u x := steps left
    have after : ListBefore paths (parent i) y w := same.symm ▸ steps right
    have reverse : ListBefore paths (parent i) y x :=
      ⟨after.1, before.2.1, after.2.2.trans (closes.2.2.trans before.2.2)⟩
    have span := short apart same otherA otherC different left.2.1 right.1 reverse first last
    have low := after.2.2
    have middle := closes.2.2
    have high := before.2.2
    omega
  · intro i j a c u s t v z apart same _ _ _ arc river starts stops _
    rcases separated apart same with first | second
    · exact lt_asymm (first arc.2.1 river.2.1).2.2 stops.2.2
    · exact lt_asymm (second arc.1 river.1).2.2 starts.2.2

private theorem cyclic_parent_distinct_near {k : ℕ} {p : Fin (k+2) → I}
    (one : ∀ i, p i ≠ p (i+1)) (two : ∀ i, p i ≠ p ((i+1)+1))
    (i j : Fin (k+2)) (distance : j = i+1 ∨ i = j+1 ∨ j = (i+1)+1 ∨ i = (j+1)+1) :
    p i ≠ p j := by
  rcases distance with rfl | rfl | rfl | rfl
  · exact one i
  · exact (one j).symm
  · exact two i
  · exact (two j).symm

private theorem bridgeSlots_full_six_of_extended_returns [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (free : BridgeFree (ListBefore paths) 3)
    (extended : NoExtendedCrossedTwoStepReturn paths pieces parent)
    (nested : NoNestedCrossedTwoStepReturn paths pieces parent)
    (b : Bridge (ListBefore pieces) 4)
    (one : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b (i+1)))
    (two : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b ((i+1)+1))) :
    Function.Injective (parent ∘ bridgeSlots b) := by
  let s := bridgeSlots b
  let p := parent ∘ s
  let v := b.vertex
  have near := cyclic_parent_distinct_near one two
  have apart (i j : Fin 6) (different : i ≠ j) : s i ≠ s j :=
    fun same => different (bridgeSlots_injective b same)
  have back := bridgeSlots_return_of_repeated_parent parent (fun {_ _ _} => steps) free (by decide) b one two
  have noThree (old : Bridge (ListBefore paths) 1) : False := (free (by decide)).false old
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : ListBefore paths (p 5) (v 0) (v 5) := steps b.riverStep
  -- The shorter bridge would use the common parent in the forward direction.
  have no03 : p 0 ≠ p 3 := by
    intro same
    have v4 : v 4 ∈ paths (p 0) := same.symm ▸ e3.2.1
    have closes := (listBefore_total e0.1 v4 (fun h => (by decide : (0 : Fin 6) ≠ 4) (b.distinctVertices h))).resolve_left
      (fun forward => noThree (threeListBridge (near 0 4 (by decide))
        (near 5 0 (by decide)) (near 5 4 (by decide)) forward e4 river))
    exact extended (apart 0 3 (by decide)) same (near 0 1 (by decide)) (near 0 2 (by decide))
      (near 1 2 (by decide)) (b.arcStep 0) (b.arcStep 1) (b.arcStep 2) (b.arcStep 3) closes
  have no14 : p 1 ≠ p 4 := by
    intro same
    have v5 : v 5 ∈ paths (p 1) := same.symm ▸ e4.2.1
    have closes := (listBefore_total e1.1 v5 (fun h => (by decide : (1 : Fin 6) ≠ 5) (b.distinctVertices h))).resolve_left
      (fun forward => noThree (threeListBridge (near 0 1 (by decide))
        (near 5 0 (by decide)) (near 5 1 (by decide)) e0 forward river))
    exact extended (apart 1 4 (by decide)) same (near 1 2 (by decide)) (near 1 3 (by decide))
      (near 2 3 (by decide)) (b.arcStep 1) (b.arcStep 2) (b.arcStep 3) (b.arcStep 4) closes
  have no25 : p 2 ≠ p 5 := by
    intro same
    have v0 : v 0 ∈ paths (p 2) := same.symm ▸ river.1
    have start := (listBefore_total v0 e2.1 (fun h => (by decide : (0 : Fin 6) ≠ 2) (b.distinctVertices h))).resolve_left
      (fun forward => noThree (threeListBridge (near 0 1 (by decide))
        (near 2 0 (by decide)) (near 2 1 (by decide)) e0 e1 forward))
    have stop : ListBefore paths (p 2) (v 5) (v 3) := (back 2 same).1
    exact nested (apart 2 5 (by decide)) same (near 2 3 (by decide)) (near 2 4 (by decide))
      (near 3 4 (by decide)) (b.arcStep 2) b.riverStep start stop
      (Or.inr ⟨b.arcStep 3,b.arcStep 4⟩)
  have three (i : Fin 6) : p i ≠ p (((i+1)+1)+1) := by
    fin_cases i
    exacts [no03, no14, no25, no03.symm, no14.symm, no25.symm]
  exact cyclic_parent_injective_through_seven (by decide) (by decide) one two three

private theorem bridgeSlots_full_seven_of_extended_returns [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (free : BridgeFree (ListBefore paths) 4)
    (extended : NoExtendedCrossedTwoStepReturn paths pieces parent)
    (nested : NoNestedCrossedTwoStepReturn paths pieces parent)
    (b : Bridge (ListBefore pieces) 5)
    (one : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b (i+1)))
    (two : ∀ i, parent (bridgeSlots b i) ≠ parent (bridgeSlots b ((i+1)+1))) :
    Function.Injective (parent ∘ bridgeSlots b) := by
  let s := bridgeSlots b
  let p := parent ∘ s
  let v := b.vertex
  have near := cyclic_parent_distinct_near one two
  have apart (i j : Fin 7) (different : i ≠ j) : s i ≠ s j :=
    fun same => different (bridgeSlots_injective b same)
  have freeThree : BridgeFree (ListBefore paths) 3 := fun _ size => free (size.trans (by decide))
  have back := bridgeSlots_return_of_repeated_parent parent (fun {_ _ _} => steps) freeThree (by decide) b one two
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have e5 : ListBefore paths (p 5) (v 5) (v 6) := steps (b.arcStep 5)
  have river : ListBefore paths (p 6) (v 0) (v 6) := steps b.riverStep
  have differentVertices {i j : Fin 7} (different : i ≠ j) : v i ≠ v j :=
    fun equal => different (b.distinctVertices equal)
  have no03 : p 0 ≠ p 3 := by
    intro same
    have v4 : v 4 ∈ paths (p 0) := same.symm ▸ e3.2.1
    have closes := (listBefore_total e0.1 v4 (differentVertices (by decide))).resolve_left (fun forward =>
      forbid_four_steps free (v ∘ ![0,4,5,6]) ![p 0,p 4,p 5,p 6]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (same.trans_ne (near 3 4 (by decide))) (near 0 5 (by decide))
          (near 0 6 (by decide)) (near 4 5 (by decide)) (near 4 6 (by decide)) (near 5 6 (by decide)))
        forward e4 e5 river)
    exact extended (apart 0 3 (by decide)) same (near 0 1 (by decide)) (near 0 2 (by decide))
      (near 1 2 (by decide)) (b.arcStep 0) (b.arcStep 1) (b.arcStep 2) (b.arcStep 3) closes
  have no14 : p 1 ≠ p 4 := by
    intro same
    have v5 : v 5 ∈ paths (p 1) := same.symm ▸ e4.2.1
    have closes := (listBefore_total e1.1 v5 (differentVertices (by decide))).resolve_left (fun forward =>
      forbid_four_steps free (v ∘ ![0,1,5,6]) ![p 0,p 1,p 5,p 6]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 0 1 (by decide)) (near 0 5 (by decide)) (near 0 6 (by decide))
          (same.trans_ne (near 4 5 (by decide))) (near 1 6 (by decide)) (near 5 6 (by decide)))
        e0 forward e5 river)
    exact extended (apart 1 4 (by decide)) same (near 1 2 (by decide)) (near 1 3 (by decide))
      (near 2 3 (by decide)) (b.arcStep 1) (b.arcStep 2) (b.arcStep 3) (b.arcStep 4) closes
  have no25 : p 2 ≠ p 5 := by
    intro same
    have v6 : v 6 ∈ paths (p 2) := same.symm ▸ e5.2.1
    have closes := (listBefore_total e2.1 v6 (differentVertices (by decide))).resolve_left (fun forward =>
      forbid_four_steps free (v ∘ ![0,1,2,6]) ![p 0,p 1,p 2,p 6]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 0 1 (by decide)) (near 0 2 (by decide)) (near 0 6 (by decide))
          (near 1 2 (by decide)) (near 1 6 (by decide)) (same.trans_ne (near 5 6 (by decide))))
        e0 e1 forward river)
    exact extended (apart 2 5 (by decide)) same (near 2 3 (by decide)) (near 2 4 (by decide))
      (near 3 4 (by decide)) (b.arcStep 2) (b.arcStep 3) (b.arcStep 4) (b.arcStep 5) closes
  -- When the parent owns the river, its other comparison has to surround it.
  have no36 : p 3 ≠ p 6 := by
    intro same
    have v0 : v 0 ∈ paths (p 3) := same.symm ▸ river.1
    have start := (listBefore_total v0 e3.1 (differentVertices (by decide))).resolve_left (fun forward =>
      forbid_four_steps free (v ∘ ![0,1,2,3]) ![p 0,p 1,p 2,p 3]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 0 1 (by decide)) (near 0 2 (by decide))
          ((near 0 6 (by decide)).trans_eq same.symm) (near 1 2 (by decide)) (near 1 3 (by decide))
          (near 2 3 (by decide))) e0 e1 e2 forward)
    have stop : ListBefore paths (p 3) (v 6) (v 4) := (back 3 same).1
    exact nested (apart 3 6 (by decide)) same (near 3 4 (by decide)) (near 3 5 (by decide))
      (near 4 5 (by decide)) (b.arcStep 3) b.riverStep start stop
      (Or.inr ⟨b.arcStep 4,b.arcStep 5⟩)
  have no62 : p 6 ≠ p 2 := by
    intro same
    have v6 : v 6 ∈ paths (p 2) := same ▸ river.2.1
    have stop := (listBefore_total e2.2.1 v6 (differentVertices (by decide))).resolve_left (fun forward =>
      forbid_four_steps free (v ∘ ![3,4,5,6]) ![p 3,p 4,p 5,p 2]
        (b.distinctVertices.comp (injective_four_tuple (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)))
        (injective_four_tuple (near 3 4 (by decide)) (near 3 5 (by decide)) (near 3 2 (by decide))
          (near 4 5 (by decide)) (near 4 2 (by decide)) ((near 5 6 (by decide)).trans_eq same))
        e3 e4 e5 forward)
    have startOld : ListBefore paths (p 6) (v 2) (v 0) := (back 6 same).1
    have start : ListBefore paths (p 2) (v 2) (v 0) := same ▸ startOld
    exact nested (apart 2 6 (by decide)) same.symm (near 2 0 (by decide)) (near 2 1 (by decide))
      (near 0 1 (by decide)) (b.arcStep 2) b.riverStep start stop
      (Or.inl ⟨b.arcStep 0,b.arcStep 1⟩)
  have no40 : p 4 ≠ p 0 := by
    intro same
    have reversed : ListBefore pieces (s 6) (v 6) (v 0) := (back 4 same).2.2
    exact lt_asymm reversed.2.2 b.riverStep.2.2
  have no51 : p 5 ≠ p 1 := by
    intro same
    have reversed : ListBefore pieces (s 6) (v 6) (v 0) := (back 5 same).2.1
    exact lt_asymm reversed.2.2 b.riverStep.2.2
  have three (i : Fin 7) : p i ≠ p (((i+1)+1)+1) := by
    fin_cases i
    exacts [no03, no14, no25, no36, no40, no51, no62]
  exact cyclic_parent_injective_through_seven (by decide) (by decide) one two three

/-- At cutoff seven, a crossed two-step return can create a bridge
only by extending both arcs or by nesting the river inside an arc
on the same parent. Opposite steps still have to stay together. -/
theorem fullBridgeFree_of_extended_crossed_return_test [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (extended : NoExtendedCrossedTwoStepReturn paths pieces parent)
    (nested : NoNestedCrossedTwoStepReturn paths pieces parent)
    (free : BridgeFree (ListBefore paths) 7) : BridgeFree (ListBefore pieces) 7 := by
  have noParallel {a c : I} {x y : V} (different : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps free.halfFree (by decide) different first second
  intro d bound
  refine ⟨fun b => (free bound).false ?_⟩
  by_cases small : d ≤ 3
  · exact listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel)
      (fun _ {_ _ _ _ _} => together) small b
  have lower : 4 ≤ d := by omega
  have near := bridgeSlots_parent_near parent (fun {_ _ _} => steps) (fun {_ _ _} => disjoint)
    (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  have atTwo (i : Fin (d+2)) : parent (bridgeSlots b i) ≠ parent (bridgeSlots b ((i+1)+1)) :=
    near.2 (by omega) i (short_cycle_self_apart lower i).1
  have remaining : d = 4 ∨ d = 5 := by omega
  refine liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b ?_
  rcases remaining with rfl | rfl
  · exact bridgeSlots_full_six_of_extended_returns parent (fun {_ _ _} => steps)
      (fun _ size => free (size.trans (by decide))) extended nested b near.1 atTwo
  · exact bridgeSlots_full_seven_of_extended_returns parent (fun {_ _ _} => steps)
      (fun _ size => free (size.trans (by decide))) extended nested b near.1 atTwo


/-- Locate the parent three-bridge and identify the corners
in its two occupied sibling pieces, or exhibit a nested river. -/
theorem halfSix_full_three_corners_or_nested_river_of_opposite_safe_split [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6)
    (b : Bridge (ListBefore pieces) 4) (earlier : b.arc 4 < b.river) :
    (∃ old : Bridge (ListBefore paths) 1,
      (parent (b.arc 0) = parent (b.arc 3) ∧ old.river = parent (b.arc 4) ∧
        old.arc 0 = parent (b.arc 0) ∧ old.arc 1 = parent b.river ∧ old.vertex 0 = b.vertex 4 ∧ old.vertex 1 = b.vertex 0) ∨
      (parent (b.arc 1) = parent (b.arc 4) ∧ old.river = parent (b.arc 0) ∧
        old.arc 0 = parent b.river ∧ old.arc 1 = parent (b.arc 1) ∧ old.vertex 1 = b.vertex 5 ∧ old.vertex 2 = b.vertex 1) ∨
      (parent (b.arc 2) = parent b.river ∧ old.river = parent (b.arc 2) ∧
        old.arc 0 = parent (b.arc 0) ∧ old.arc 1 = parent (b.arc 1) ∧ old.vertex 0 = b.vertex 0 ∧ old.vertex 2 = b.vertex 2)) ∨
    (parent (b.arc 2) = parent b.river ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 2) (b.vertex 0) ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 5) (b.vertex 3)) := by
  let s := bridgeSlots b
  let p := parent ∘ s
  let v := b.vertex
  have noParallel {a c : I} {x y : V} (apart : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps half (by decide) apart first second
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  have two (i : Fin 6) : p i ≠ p ((i+1)+1) :=
    nearby.2 (by decide) i (short_cycle_self_apart (by decide) i).1
  have near (i j : Fin 6) (apart : i ≠ j) (nonopposite : j ≠ i+3) : p i ≠ p j :=
    cyclic_parent_distinct_near nearby.1 two i j (cyclicNearSix i j apart nonopposite)
  have early : p 4 < p 5 := (mono earlier.le).lt_of_ne (near 4 5 (by decide) (by decide))
  have e0 : ListBefore paths (p 0) (v 0) (v 1) := steps (b.arcStep 0)
  have e1 : ListBefore paths (p 1) (v 1) (v 2) := steps (b.arcStep 1)
  have e2 : ListBefore paths (p 2) (v 2) (v 3) := steps (b.arcStep 2)
  have e3 : ListBefore paths (p 3) (v 3) (v 4) := steps (b.arcStep 3)
  have e4 : ListBefore paths (p 4) (v 4) (v 5) := steps (b.arcStep 4)
  have river : ListBefore paths (p 5) (v 0) (v 5) := steps b.riverStep
  have short {a c r : I} {x y z : V} (ac : a ≠ c) (ra : r ≠ a) (rc : r ≠ c)
      (first : ListBefore paths a x y) (last : ListBefore paths c y z)
      (riverStep : ListBefore paths r x z) (early : c < r) : False :=
    half (by decide) (threeListBridge ac ra rc first last riverStep) early
  by_cases same03 : p 0 = p 3
  · have v4 : v 4 ∈ paths (p 0) := same03.symm ▸ e3.2.1
    rcases listBefore_total e0.1 v4 (fun h => (by decide : (0 : Fin 6) ≠ 4) (b.distinctVertices h)) with forward | back
    · exact (short (near 0 4 (by decide) (by decide)) (near 5 0 (by decide) (by decide))
        (near 5 4 (by decide) (by decide)) forward e4 river early).elim
    · let old := threeListBridge (near 0 5 (by decide) (by decide))
        (near 4 0 (by decide) (by decide)) (near 4 5 (by decide) (by decide)) back river e4
      exact Or.inl ⟨old,Or.inl ⟨same03,rfl,rfl,rfl,rfl,rfl⟩⟩
  by_cases same14 : p 1 = p 4
  · have v5 : v 5 ∈ paths (p 1) := same14.symm ▸ e4.2.1
    rcases listBefore_total e1.1 v5 (fun h => (by decide : (1 : Fin 6) ≠ 5) (b.distinctVertices h)) with forward | back
    · exact (short (near 0 1 (by decide) (by decide)) (near 5 0 (by decide) (by decide))
        (near 5 1 (by decide) (by decide)) e0 forward river (same14.symm ▸ early)).elim
    · let old := threeListBridge (near 5 1 (by decide) (by decide))
        (near 0 5 (by decide) (by decide)) (near 0 1 (by decide) (by decide)) river back e0
      exact Or.inl ⟨old,Or.inr (Or.inl ⟨same14,rfl,rfl,rfl,rfl,rfl⟩)⟩
  have same25 : p 2 = p 5 := by
    by_contra apart
    have reverse : p 5 ≠ p 2 := fun same => apart same.symm
    have reverse03 : p 3 ≠ p 0 := fun same => same03 same.symm
    have reverse14 : p 4 ≠ p 1 := fun same => same14 same.symm
    have atThree (i : Fin 6) : p i ≠ p (((i+1)+1)+1) := by
      fin_cases i
      exacts [same03, same14, apart, reverse03, reverse14, reverse]
    have injective := cyclic_parent_injective_through_seven (by decide) (by decide) nearby.1 two atThree
    exact half (by decide) (liftBridgeOfInjectiveSlots parent (fun {_ _ _} => steps) b injective) early
  have v0 : v 0 ∈ paths (p 2) := same25.symm ▸ river.1
  have v5 : v 5 ∈ paths (p 2) := same25.symm ▸ river.2.1
  have leave : ListBefore paths (p 2) (v 5) (v 3) :=
    (listBefore_total e2.2.1 v5 (fun h => (by decide : (3 : Fin 6) ≠ 5) (b.distinctVertices h))).resolve_left
      (fun forward => short (near 3 4 (by decide) (by decide)) (near 2 3 (by decide) (by decide))
        (near 2 4 (by decide) (by decide)) e3 e4 forward (same25.symm ▸ early))
  rcases listBefore_total v0 e2.1 (fun h => (by decide : (0 : Fin 6) ≠ 2) (b.distinctVertices h)) with forward | enter
  · let old := threeListBridge (near 0 1 (by decide) (by decide))
      (near 2 0 (by decide) (by decide)) (near 2 1 (by decide) (by decide)) e0 e1 forward
    exact Or.inl ⟨old,Or.inr (Or.inr ⟨same25,rfl,rfl,rfl,rfl,rfl⟩)⟩
  · exact Or.inr ⟨same25,enter,leave⟩

/-- A failed projection at half cutoff six either supplies one of three
original full-three bridges on the displayed parents or strictly nests the
river inside the middle arc. This uses only original half-six exclusion. -/
theorem halfSix_full_three_or_nested_river_of_opposite_safe_split [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6)
    (b : Bridge (ListBefore pieces) 4) (earlier : b.arc 4 < b.river) :
    (∃ old : Bridge (ListBefore paths) 1,
      (parent (b.arc 0) = parent (b.arc 3) ∧ old.river = parent (b.arc 4) ∧
        old.arc 0 = parent (b.arc 0) ∧ old.arc 1 = parent b.river) ∨
      (parent (b.arc 1) = parent (b.arc 4) ∧ old.river = parent (b.arc 0) ∧
        old.arc 0 = parent b.river ∧ old.arc 1 = parent (b.arc 1)) ∨
      (parent (b.arc 2) = parent b.river ∧ old.river = parent (b.arc 2) ∧
        old.arc 0 = parent (b.arc 0) ∧ old.arc 1 = parent (b.arc 1))) ∨
    (parent (b.arc 2) = parent b.river ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 2) (b.vertex 0) ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 5) (b.vertex 3)) := by
  obtain ⟨old, h | h | h⟩ | nested := halfSix_full_three_corners_or_nested_river_of_opposite_safe_split parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half b earlier
  · exact Or.inl ⟨old,Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩
  · exact Or.inl ⟨old,Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)⟩
  · exact Or.inl ⟨old,Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)⟩
  · exact Or.inr nested

/-- If the original rows forbid half bridges through six and full bridges
through three, a new half-six bridge in an opposite-safe split can only
come from its river nested inside its middle arc on a common parent. -/
theorem halfSix_nested_river_of_opposite_safe_split [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6) (three : BridgeFree (ListBefore paths) 3)
    (b : Bridge (ListBefore pieces) 4) (earlier : b.arc 4 < b.river) :
    parent (b.arc 2) = parent b.river ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 2) (b.vertex 0) ∧
      ListBefore paths (parent (b.arc 2)) (b.vertex 5) (b.vertex 3) := by
  obtain ⟨old,_⟩ | nested := halfSix_full_three_or_nested_river_of_opposite_safe_split parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half b earlier
  · exact ((three (by decide)).false old).elim
  · exact nested

/-- On full-three-free parents, only the right nested return with final
piece earlier than the river needs to be tested. Sibling pieces may interleave. -/
theorem halfSixFree_of_earlier_nested_right_return_test [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6) (three : BridgeFree (ListBefore paths) 3)
    (nested : ∀ ⦃i j a c : J⦄ ⦃u s t v z : V⦄, i ≠ j → parent i = parent j →
      parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
      ListBefore pieces i u v → ListBefore pieces j s t →
      ListBefore paths (parent i) u s → ListBefore paths (parent i) t v →
      ListBefore pieces a v z → ListBefore pieces c z t → c < j → False) :
    HalfBridgeFree (ListBefore pieces) 6 := by
  intro k bound b earlier
  have noParallel {a c : I} {x y : V} (apart : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps three.halfFree (by decide) apart first second
  by_cases short : k ≤ 3
  · let old := listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) short b
    exact half bound old ((mono earlier.le).lt_of_ne (old.river_ne_arc _).symm)
  have size : k = 4 := by omega
  subst k
  obtain ⟨same, enter, leave⟩ := halfSix_nested_river_of_opposite_safe_split parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half three b earlier
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  have apart : b.arc 2 ≠ b.river := (b.river_ne_arc 2).symm
  exact nested apart same (nearby.1 2) (nearby.2 (by decide) 2 (by decide)) (nearby.1 3)
    (b.arcStep 2) b.riverStep enter leave (b.arcStep 3) (b.arcStep 4) earlier

/-- The test that excludes either direction of a nested crossed return
also preserves half-six exclusion for interleaved pieces. -/
theorem halfSixFree_of_nested_return_test [LinearOrder I] [LinearOrder J]
    {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6) (three : BridgeFree (ListBefore paths) 3)
    (nested : NoNestedCrossedTwoStepReturn paths pieces parent) :
    HalfBridgeFree (ListBefore pieces) 6 := by
  apply halfSixFree_of_earlier_nested_right_return_test parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half three
  intro i j a c u s t v z apart same otherA otherC different outer inner enter leave first last _
  exact nested apart same otherA otherC different outer inner enter leave (Or.inr ⟨first,last⟩)

/-- Keep the two corners of each relevant parent three-bridge comparison
in one piece whenever both survive. The nested right-return test
then preserves half-six exclusion. -/
theorem halfSixFree_of_cohabiting_three_bridge_corners_and_earlier_nested_right_return_test
    [LinearOrder I] [LinearOrder J] {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6)
    (cohabit : ∀ (old : Bridge (ListBefore paths) 1) ⦃i j : J⦄,
      parent i = parent j →
      ((parent i = old.river ∧ old.vertex 0 ∈ pieces i ∧ old.vertex 2 ∈ pieces j) ∨
        (parent i = old.arc 0 ∧ old.vertex 0 ∈ pieces i ∧ old.vertex 1 ∈ pieces j) ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0 ∧
          old.vertex 1 ∈ pieces i ∧ old.vertex 2 ∈ pieces j)) →
      i = j)
    (nested : ∀ ⦃i j a c : J⦄ ⦃u s t v z : V⦄, i ≠ j → parent i = parent j →
      parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
      ListBefore pieces i u v → ListBefore pieces j s t →
      ListBefore paths (parent i) u s → ListBefore paths (parent i) t v →
      ListBefore pieces a v z → ListBefore pieces c z t → c < j → False) :
    HalfBridgeFree (ListBefore pieces) 6 := by
  intro k bound b earlier
  have noParallel {a c : I} {x y : V} (apart : a ≠ c)
      (first : ListBefore paths a x y) (second : ListBefore paths c x y) : False :=
    no_parallel_list_steps half (by decide) apart first second
  by_cases short : k ≤ 3
  · let old := listBridge_after_opposite_safe_split_through_five parent (fun {_ _ _} => steps)
      (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) short b
    exact half bound old ((mono earlier.le).lt_of_ne (old.river_ne_arc _).symm)
  have size : k = 4 := by omega
  subst k
  have nearby := bridgeSlots_parent_near parent (fun {_ _ _} => steps)
    (fun {_ _ _} => disjoint) (fun _ {_ _ _ _} => noParallel) (fun _ {_ _ _ _ _} => together) b
  rcases halfSix_full_three_corners_or_nested_river_of_opposite_safe_split parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half b earlier with
    ⟨old, case03 | case14 | case25⟩ | ⟨same, enter, leave⟩
  · obtain ⟨same, _, first, _, x, y⟩ := case03
    have close := cohabit old same.symm (Or.inr (Or.inl
      ⟨same.symm.trans first.symm, x ▸ (b.arcStep 3).2.1, y ▸ (b.arcStep 0).1⟩))
    exact (by decide : (3 : Fin 5) ≠ 0) (b.distinctArcs close)
  · obtain ⟨same, _, first, last, y, z⟩ := case14
    have apart : parent (b.arc 4) ≠ parent b.river := nearby.1 4
    have early := (mono earlier.le).lt_of_ne apart
    have arcOrder : old.arc 1 < old.arc 0 := by
      rw [last, first, same]
      exact early
    have close := cohabit old same.symm (Or.inr (Or.inr
      ⟨same.symm.trans last.symm, arcOrder, y ▸ (b.arcStep 4).2.1, z ▸ (b.arcStep 1).1⟩))
    exact (by decide : (4 : Fin 5) ≠ 1) (b.distinctArcs close)
  · obtain ⟨same, river, _, _, x, z⟩ := case25
    have close := cohabit old same.symm (Or.inl
      ⟨same.symm.trans river.symm, x ▸ b.riverStep.1, z ▸ (b.arcStep 2).1⟩)
    exact b.river_ne_arc 2 close
  · exact nested (b.river_ne_arc 2).symm same
      (nearby.1 2) (nearby.2 (by decide) 2 (by decide)) (nearby.1 3)
      (b.arcStep 2) b.riverStep enter leave (b.arcStep 3) (b.arcStep 4) earlier

/-- A supporting row needs to stay intact when it is a river or first
arc of a full three-bridge, or a final arc earlier than its first arc.
Other rows can interleave subject to the earlier right-return test. -/
theorem halfSixFree_of_intact_three_bridge_roles_and_earlier_nested_right_return_test
    [LinearOrder I] [LinearOrder J] {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6)
    (intact : ∀ (old : Bridge (ListBefore paths) 1) ⦃i j : J⦄,
      parent i = parent j →
      (parent i = old.river ∨ parent i = old.arc 0 ∨
        (parent i = old.arc 1 ∧ old.arc 1 < old.arc 0)) →
      pieces i ≠ [] → pieces j ≠ [] → i = j)
    (nested : ∀ ⦃i j a c : J⦄ ⦃u s t v z : V⦄, i ≠ j → parent i = parent j →
      parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
      ListBefore pieces i u v → ListBefore pieces j s t →
      ListBefore paths (parent i) u s → ListBefore paths (parent i) t v →
      ListBefore pieces a v z → ListBefore pieces c z t → c < j → False) :
    HalfBridgeFree (ListBefore pieces) 6 := by
  refine halfSixFree_of_cohabiting_three_bridge_corners_and_earlier_nested_right_return_test parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half ?_
    (fun {i j a c u s t v z} => @nested i j a c u s t v z)
  intro old i j same role
  rcases role with ⟨r,x,z⟩ | ⟨a,x,y⟩ | ⟨a,earlier,y,z⟩
  · exact intact old same (Or.inl r) (List.ne_nil_of_mem x) (List.ne_nil_of_mem z)
  · exact intact old same (Or.inr (Or.inl a)) (List.ne_nil_of_mem x) (List.ne_nil_of_mem y)
  · exact intact old same (Or.inr (Or.inr ⟨a,earlier⟩)) (List.ne_nil_of_mem y) (List.ne_nil_of_mem z)

/-- Original full three-bridges can be present when their supporting
rows keep a single nonempty piece. Other rows may interleave their pieces,
subject to the earlier right-return test. -/
theorem halfSixFree_of_intact_three_bridge_rows_and_earlier_nested_right_return_test
    [LinearOrder I] [LinearOrder J] {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, ListBefore pieces i x y → ListBefore paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (together : ∀ {i j q x y}, parent i = parent j → parent i ≠ parent q →
      ListBefore paths (parent i) x y → ListBefore pieces q y x → x ∈ pieces i → y ∈ pieces j → i = j)
    (half : HalfBridgeFree (ListBefore paths) 6)
    (intact : ∀ (old : Bridge (ListBefore paths) 1) ⦃i j : J⦄,
      parent i = parent j → (parent i = old.river ∨ ∃ a, parent i = old.arc a) →
      pieces i ≠ [] → pieces j ≠ [] → i = j)
    (nested : ∀ ⦃i j a c : J⦄ ⦃u s t v z : V⦄, i ≠ j → parent i = parent j →
      parent i ≠ parent a → parent i ≠ parent c → parent a ≠ parent c →
      ListBefore pieces i u v → ListBefore pieces j s t →
      ListBefore paths (parent i) u s → ListBefore paths (parent i) t v →
      ListBefore pieces a v z → ListBefore pieces c z t → c < j → False) :
    HalfBridgeFree (ListBefore pieces) 6 := by
  apply halfSixFree_of_intact_three_bridge_roles_and_earlier_nested_right_return_test parent mono
    (fun {_ _ _} => steps) (fun {_ _ _} => disjoint) (fun {_ _ _ _ _} => together) half
    _ (fun {i j a c u s t v z} => @nested i j a c u s t v z)
  intro old i j same on first second
  apply intact old same _ first second
  rcases on with river | initial | ⟨final,_⟩
  · exact Or.inl river
  · exact Or.inr ⟨0,initial⟩
  · exact Or.inr ⟨1,final⟩

end OnlineReachabilityPreservers
