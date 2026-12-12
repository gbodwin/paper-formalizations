import OnlineReachabilityPreservers.FullSevenOpenSides
import OnlineReachabilityPreservers.RainbowListSearch

/-! A boundary of the minimum-return proof, not of the cleaning claim. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SourceAudit
open OpenTurn

local instance sixTurnDecidableBefore (rows : Fin 9 → List (Fin 9)) (i x y : Fin 9) :
    Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

/-- The first three rows form a triangle. The other six supply
three alternative landings, each strictly earlier along its own row. -/
def sixTurnRows : Fin 9 → List (Fin 9) :=
  ![[3,0,1],[4,1,2],[5,2,0],[0,6],[6,5],[2,7],[7,4],[1,8],[8,3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
set_option synthInstance.maxSize 3000 in
private theorem sixTurnSearch : ∀ (fuel : Fin 6) (row x y : Fin 9),
    BeforeIn sixTurnRows row x y →
    rainbowSearch sixTurnRows fuel.val ((List.finRange 9).filter (fun i => decide (i ≠ row))) x y = false := by
  decide +kernel

theorem sixTurnRows_fullFree : BridgeFree (BeforeIn sixTurnRows) 6 := by
  intro k small
  refine ⟨fun b => ?_⟩
  let allowed := (List.finRange 9).filter (fun i => decide (i ≠ b.river))
  have present (i : Fin (k+1)) : b.arc i ∈ allowed :=
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (b.river_ne_arc i).symm⟩
  have found := rainbowSearch_of_chain sixTurnRows b.vertex b.arc b.distinctArcs allowed present b.arcStep
  have absent := sixTurnSearch ⟨k+1,by omega⟩ b.river _ _ b.riverStep
  change rainbowSearch sixTurnRows (k+1) allowed (b.vertex 0) (b.vertex (Fin.last (k+1))) = false at absent
  rw [absent] at found
  contradiction

def EarliestOpenRecords {I V : Type*} [DecidableEq V] (rows : I → List V) (F : I × V → I × I) : Prop :=
  ∀ ⦃T P Q y x z⦄, OpenTurn.Open rows T P Q y x z →
    ∃ a u, OpenTurn.Open rows T (F (T,y)).1 (F (T,y)).2 y a u ∧
      (rows T).idxOf u ≤ (rows T).idxOf z

theorem earliestOpenRecords_exist {I V : Type*} [DecidableEq V] (rows : I → List V) :
    ∃ F, EarliestOpenRecords rows F := by
  classical
  have pick (t : I × V) : ∃ f : I × I, ∀ ⦃P Q x z⦄, OpenTurn.Open rows t.1 P Q t.2 x z →
      ∃ a u, OpenTurn.Open rows t.1 f.1 f.2 t.2 a u ∧ (rows t.1).idxOf u ≤ (rows t.1).idxOf z := by
    let hit (j : ℕ) := ∃ P Q x z, OpenTurn.Open rows t.1 P Q t.2 x z ∧ (rows t.1).idxOf z = j
    by_cases ok : ∃ j, hit j
    · obtain ⟨A,B,a,u,h,e⟩ := Nat.find_spec ok
      refine ⟨(A,B),?_⟩
      intro P Q x z g
      refine ⟨a,u,h,?_⟩
      exact e.trans_le (Nat.find_min' ok ⟨P,Q,x,z,g,rfl⟩)
    exact ⟨(t.1,t.1),fun P Q x z g => (ok ⟨_,P,Q,x,z,g,rfl⟩).elim⟩
  choose F spec using pick
  exact ⟨F,fun T _ _ y _ _ g => spec (T,y) g⟩

theorem sixTurnRows_miss_all (F : Fin 9 × Fin 9 → Fin 9 × Fin 9)
    (h : EarliestOpenRecords sixTurnRows F) :
    OpenTurn.Open sixTurnRows 2 0 1 0 1 2 ∧
    F (2,0) ≠ (0,1) ∧ F (1,2) ≠ (2,0) ∧ F (0,1) ≠ (1,2) := by
  refine ⟨by constructor <;> decide,?_,?_,?_⟩
  · intro e
    obtain ⟨a,u,g,le⟩ := h (show OpenTurn.Open sixTurnRows 2 3 4 0 6 5 by constructor <;> decide)
    rw [e] at g
    exact (by decide : ∀ u : Fin 9, u ∈ sixTurnRows 1 →
      (sixTurnRows 2).idxOf u ≤ (sixTurnRows 2).idxOf 5 → False) u g.xz.2.1 le
  · intro e
    obtain ⟨a,u,g,le⟩ := h (show OpenTurn.Open sixTurnRows 1 5 6 2 7 4 by constructor <;> decide)
    rw [e] at g
    exact (by decide : ∀ u : Fin 9, u ∈ sixTurnRows 0 →
      (sixTurnRows 1).idxOf u ≤ (sixTurnRows 1).idxOf 4 → False) u g.xz.2.1 le
  intro e
  obtain ⟨a,u,g,le⟩ := h (show OpenTurn.Open sixTurnRows 0 7 8 1 8 3 by constructor <;> decide)
  rw [e] at g
  exact (by decide : ∀ u : Fin 9, u ∈ sixTurnRows 2 →
    (sixTurnRows 0).idxOf u ≤ (sixTurnRows 0).idxOf 3 → False) u g.xz.2.1 le

theorem sixTurnRows_not_fullSeven : ¬ BridgeFree (BeforeIn sixTurnRows) 7 := by
  intro free
  have step (i x y : Fin 9) (h : BeforeIn sixTurnRows i x y) := h
  exact clash free (step 0 0 1 (by decide))
    (pref (.inr (step 3 0 6 (by decide)))
      (pref (.inr (step 4 6 5 (by decide)))
        (pref (.inr (step 2 5 2 (by decide)))
          (pref (.inr (step 5 2 7 (by decide)))
            (pref (.inr (step 6 7 4 (by decide)))
              (one (step 1 4 1 (by decide))) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)) (by decide) (by decide)

end OnlineReachabilityPreservers.SourceAudit
