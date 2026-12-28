import RestorableShortestPaths.CoreFrameBlocks

/-!
# Reconstructing shorter prefix records from previously received blocks

CoreFrameBlocks.lean is the independent receiver proof from the replay
workspace restorable-frames-bbf337d, original filename FrameBlocks.lean,
SHA-256 523a78feffc22d393b1db4c5a2afc1390fefde47be66f9a5ab69cc0b1702334b.

This module proves the fallback and omission identities directly from
the base-plan recursion. They hold for any local table of parent labels.
The receiver never needs a proof of shortest paths or the graph itself.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

variable {n H L B : Nat} {s x : Fin n} {e : Arc (Fin n)} {A : State n}
    {base : Cell n}

theorem empty_ancestors (h : (basePlan base).parent x = none) (j : Nat) :
    (basePlan base).send j x = none := by
  rw [plan_nil h]
  simp [basePlan]

theorem base_collect (base : Cell n) (x : Fin n) (j : Nat) :
    (basePlan base).collect (j+1) x =
      match (basePlan base).parent x with
      | none => []
      | some y => (basePlan base).collect j y ++ [(y,x)] := by
  cases h : (basePlan base).parent x with
  | none =>
    simp only [Plan.collect,empty_ancestors h]
    simp
  | some y =>
    have h₀ : (basePlan base).send 0 x = some (y,x) := by rw [Plan.send,h]
    have hs (k : Nat) : (basePlan base).send (k+1) x = (basePlan base).send k y := by
      rw [Plan.send,h]
    simp [Plan.collect,List.range_succ_eq_map,h₀,List.filterMap_map,hs]

theorem base_tail (base : Cell n) (x : Fin n) (hl : L ≤ H) :
    tail L ((basePlan base).collect H x) = (basePlan base).collect L x := by
  induction L generalizing H x with
  | zero => simp [tail,Plan.collect]
  | succ L ih =>
    cases H with
    | zero => omega
    | succ H =>
      rw [base_collect,base_collect]
      cases (basePlan base).parent x with
      | none => simp [tail]
      | some y =>
        have hh : tail (L+1) ((basePlan base).collect H y ++ [(y,x)]) =
            tail L ((basePlan base).collect H y) ++ [(y,x)] := by
          simp only [tail,List.length_append,List.length_cons,List.length_nil,
            Nat.add_sub_add_right]
          rw [List.drop_append_of_le_length (Nat.sub_le ..)]
        rw [hh,ih y (by omega)]

theorem base_shrink (A : State n) (x s : Fin n) (hl : L ≤ H) :
    (baseTable A H x s).map (shrink L) = baseTable A L x s := by
  simp [baseTable,gather,shrink,Function.comp_def,base_tail _ _ hl]

theorem tested_active (ht : tested base H e x = true) (B : Nat) :
    (offset (one e) (data₀ base H B) H B x).isSome = true := by
  have hh : H ≤ width H B := by unfold width;omega
  have hk : width H B ≤ stored H B := by unfold stored;omega
  have hq : (query (data₀ base H B) x (width H B) (one e).first).isSome = true := by
    unfold query data₀
    unfold tested at ht
    cases he : base x with
    | none => simp [gather,he] at ht
    | some a =>
      simp only [gather,he,Option.map_some,Option.bind_some,Record.find,locate_some,one] at ht ⊢
      exact (window_iff.mp ((window_iff.mpr (show ¬ Avoids
        (tail H ((basePlan base).collect (stored H B) x)) e by
          rw [base_tail base x (hh.trans hk),← base_tail base x (Nat.le_refl H)]
          exact ht)).grow hh))
  have ha : allNear (one e) (data₀ base H B) x (width H B) = true := by
    apply List.all_eq_true.mpr
    intro cut hc
    obtain rfl : cut = (one e).first := List.mem_singleton.mp hc
    exact hq
  rw [offset,ite_eq_left ha]
  exact hq

end RestorableShortestPaths.Distributed.Truncated.Blocks
