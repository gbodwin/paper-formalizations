import OnlineReachabilityPreservers.OfflineNativeClock
import OnlineReachabilityPreservers.SteinerUnaryCanonicalGraphWordMachine

/-! The native sorter visits the exact order used by offlinePrune. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing

variable {n : ℕ}

theorem order_eq (G : List (Arc n)) : steinerPresentArcQueries G.toFinset = order G := by
  let lex : Arc n ≃ Fin n ×ₗ Fin n := toLex
  let keys := G.toFinset.map lex.toEmbedding
  have keyCount : keys.card = G.toFinset.card := Finset.card_map lex.toEmbedding
  have eq : G.toFinset.image toLex = keys := (Finset.map_eq_image lex.toEmbedding G.toFinset).symm
  unfold order
  rw [eq]
  apply List.ext_getElem
  · rw [steinerPresentArcQueries_length,List.length_map,Finset.length_sort,keyCount]
  intro i h _
  have small : i < G.toFinset.card := by rwa [steinerPresentArcQueries_length] at h
  have pos := steinerPresentArcQueries_get G.toFinset ⟨i,small⟩
  have ordered : lex ((steinerArcIndex G.toFinset).symm ⟨i,small⟩).val =
      keys.orderEmbOfFin keyCount ⟨i,small⟩ := rfl
  rw [Finset.orderEmbOfFin_apply] at ordered
  rw [List.getElem_map]
  exact pos.trans (lex.symm_apply_eq.mpr ordered)

abbrev sorter : Sorter where
  L := steinerUnaryCanonicalGraphWordMachine.Λ
  S := steinerUnaryCanonicalGraphWordMachine.σ
  labels := steinerUnaryCanonicalGraphWordMachine.ΛFin
  regs := steinerUnaryCanonicalGraphWordMachine.σFin
  entry := steinerUnaryCanonicalGraphWordMachine.main
  init := steinerUnaryCanonicalGraphWordMachine.initialState
  code := steinerUnaryCanonicalGraphWordMachine.m

noncomputable def sortedRun (G : List (Arc n)) :
    let raw := encodeSteinerUnaryGraphHopCodes G
    SortRun sorter raw (encodeSteinerUnaryGraphHopCodes (order G))
      (steinerUnaryCanonicalGraphWordClock.eval raw.length) := by
  intro raw
  let M := steinerUnaryCanonicalGraphWordMachine
  let out := encodeSteinerUnaryGraphHopCodes (order G)
  have r := steinerUnaryCanonicalGraphWordMachine_run G
  dsimp only at r
  rw [order_eq] at r
  have start : initList M raw = ⟨some M.main,M.initialState,fun i => if i=5 then raw else []⟩ := by
    apply congrArg (TM2.Cfg.mk (some M.main) M.initialState)
    funext i
    fin_cases i <;> rfl
  have finish : haltList M out = ⟨none,M.initialState,fun i => if i=0 then out else []⟩ := by
    apply congrArg (TM2.Cfg.mk none M.initialState)
    funext i
    fin_cases i <;> rfl
  change EvalsToInTime (TM2.step M.m) (initList M raw) (some (haltList M out)) _ at r
  rw [start,finish] at r
  exact r

end OnlineReachabilityPreservers.OfflineController
