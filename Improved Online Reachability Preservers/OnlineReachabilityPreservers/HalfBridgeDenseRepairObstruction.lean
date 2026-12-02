import Mathlib.Data.Fintype.Perm
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.HalfBridgeTriangleGluing
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! Dense half-bridge-free systems can fail the proposed two-class repair. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

private def triangleRowIndex (n : ℕ) : Fin n ×ₗ Fin 3 ≃ Fin (n * 3) :=
  (ofLex : Fin n ×ₗ Fin 3 ≃ Fin n × Fin 3).trans finProdFinEquiv

private theorem triangleRowIndex_strictMono (n : ℕ) : StrictMono (triangleRowIndex n) := by
  intro a b earlier
  have lex : toLex (ofLex a) < toLex (ofLex b) := earlier
  change ((ofLex a).2 : ℕ) + 3 * (ofLex a).1 < ((ofLex b).2 : ℕ) + 3 * (ofLex b).1
  rcases Prod.Lex.toLex_lt_toLex.mp lex with left | ⟨same, right⟩
  · have outer : ((ofLex a).1 : ℕ) < (ofLex b).1 := left
    have bound := (ofLex a).2.isLt
    omega
  · have equal := congrArg Fin.val same
    have inner : ((ofLex a).2 : ℕ) < (ofLex b).2 := right
    omega

private theorem triangleBlockRows_length_ge_two {copies : ℕ} (large : 2 ≤ copies) (i : Fin 3) :
    2 ≤ (triangleBlockRows copies i).length := by
  classical
  have neighbors : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j := by decide
  obtain ⟨j, different⟩ := neighbors i
  have edge : (⊤ : SimpleGraph (Fin 3)).Adj i j := by simpa using different
  obtain ⟨x, y, step, _⟩ := (rowReversalPaths_reverse_iff _ large i j).mpr edge
  change Before (triangleBlockRows copies) i x y at step
  by_contra! short
  have left : x ∈ triangleBlockRows copies i := step.1
  have right : y ∈ triangleBlockRows copies i := step.2.1
  have positive := List.length_pos_of_mem left
  obtain ⟨vertex, one⟩ := List.length_eq_one_iff.mp
    (show (triangleBlockRows copies i).length = 1 by omega)
  rw [one] at left right
  exact listBefore_ne step ((List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm)

/-- For every prescribed density and half cutoff, there is a finite simple
path system with at least that density in both budgets. Every deletion-only
repair that makes opposite-order pairs cross two fixed row classes keeps
strictly less than six sevenths of its incidences. -/
theorem exists_dense_halfFree_no_six_sevenths_two_class_repair (cutoff density : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ paths : Fin (n * 3) → List (Fin n),
      (∀ i, (paths i).Nodup ∧ 2 ≤ (paths i).length) ∧
      Function.Injective paths ∧ HalfBridgeFree (Before paths) cutoff ∧
      density * max n (n * 3) < (∑ i, (paths i).length) ∧
      ∀ (kept : Fin (n * 3) → List (Fin n)) (classes : Fin (n * 3) → Bool),
        (∀ i, (kept i).Sublist (paths i)) →
        (∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j) →
        7 * (∑ i, (kept i).length) < 6 * (∑ i, (paths i).length) := by
  classical
  let copies := max 8 (density + 1)
  let radius := 2 * max 2 cutoff
  let P := ReducedWordGroup (3 * copies) radius
  let _ : Fintype (ReducedWordBall (3 * copies) radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs
    (Fintype (Equiv.Perm (ReducedWordBall (3 * copies) radius)))
  let n := Fintype.card P
  have posN : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have posRadius : 0 < radius := by dsimp [radius]; omega
  have large : 8 ≤ copies := le_max_left _ _
  let labels : P ≃ Fin n := Fintype.equivFin P
  let supports (g : Fin n) : List (Fin n) :=
    (reducedWordSupport (labels.symm g)).map labels
  let supportIso : (pathIncidenceGraph supports) ≃g
      (pathIncidenceGraph (reducedWordSupport (size := 3 * copies) (limit := radius))) :=
    { toEquiv := Equiv.sumCongr labels.symm labels.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [pathIncidenceGraph, supports, List.mem_map]
        all_goals
          constructor
          · intro on
            exact ⟨_, on, labels.apply_symm_apply _⟩
          · rintro ⟨x, on, image⟩
            exact (show x = _ by
              simpa only [Equiv.symm_apply_apply] using congrArg labels.symm image) ▸ on }
  have girth : ((2 * max 2 cutoff : ℕ) : ℕ∞) < (pathIncidenceGraph supports).egirth := by
    rw [supportIso.egirth_eq]
    exact reducedWordSupport_egirth _ _
  have count : Fintype.card (TriangleBlockVertex copies) = 3 * copies := by
    rw [← Nat.card_eq_fintype_card, triangleBlockVertex_card]
  let localLabels := Fintype.equivFinOfCardEq count
  let embed (g : Fin n) : TriangleBlockVertex copies ↪ Fin n :=
    localLabels.toEmbedding.trans ((reducedWordSupportEmbedding posRadius (labels.symm g)).trans
      labels.toEmbedding)
  have covered (g : Fin n) (x : TriangleBlockVertex copies) : embed g x ∈ supports g :=
    List.mem_map.mpr ⟨_, reducedWordSupportEmbedding_mem posRadius (labels.symm g) (localLabels x), rfl⟩
  let glued := triangleBlockGluedRows embed
  let index := triangleRowIndex n
  let paths (i : Fin (n * 3)) := glued (index.symm i)
  have halfGlued := triangleBlockGluedRows_halfFree supports embed covered girth
  have halfMaximum : HalfBridgeFree (Before paths) (max 2 cutoff) := by
    intro k short b earlier
    let pulled : Bridge (Before glued) k :=
      b.mapPaths index.symm index.symm.injective (fun _ _ _ h => h)
    exact halfGlued short pulled ((triangleRowIndex_strictMono n).lt_iff_lt.mp
      (show index (pulled.arc (Fin.last k)) < index pulled.river by
        simpa only [pulled, Bridge.mapPaths, Function.comp_apply, Equiv.apply_symm_apply] using earlier))
  have simple (i : Fin (n * 3)) : (paths i).Nodup :=
    (triangleBlockRows_simple copies _).map (embed _).injective
  have long (i : Fin (n * 3)) : 2 ≤ (paths i).length := by
    dsimp [paths, glued, triangleBlockGluedRows]
    rw [List.length_map]
    exact triangleBlockRows_length_ge_two (by omega) _
  have mass : (∑ i, (paths i).length) = n * (6 * copies) := by
    calc
      _ = ∑ i, (glued i).length := Fintype.sum_equiv index.symm _ _ (fun _ => rfl)
      _ = _ := by simpa only [Fintype.card_fin] using triangleBlockGluedRows_mass embed
  refine ⟨n, posN, paths, fun i => ⟨simple i, long i⟩,
    nontrivial_halfFree_paths_injective simple long (le_max_left _ _) halfMaximum,
    fun {_} short => halfMaximum (short.trans (le_max_right _ _)), ?_, ?_⟩
  · have enough := le_max_right 8 (density + 1)
    have scale : max n (n * 3) = n * 3 := max_eq_right (by omega)
    rw [scale, mass, show density * (n * 3) = n * (3 * density) by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_left (by omega) posN
  · intro kept classes sub separate
    let keptGlued (i : Fin n ×ₗ Fin 3) := kept (index i)
    have keeps (i : Fin n ×ₗ Fin 3) : (keptGlued i).Sublist (glued i) := by
      simpa only [paths, Equiv.symm_apply_apply] using sub (index i)
    have split {i j x y} (different : i ≠ j) (left : Before keptGlued i x y)
        (right : Before keptGlued j y x) : (classes ∘ index) i ≠ (classes ∘ index) j :=
      separate (fun equal => different (index.injective equal)) left right
    let _ : Nonempty (Fin n) := ⟨⟨0, posN⟩⟩
    have loss := triangleBlockGluedRows_no_six_sevenths_repair large embed keptGlued keeps
      (classes ∘ index) (fun {_ _ _ _} => split)
    have keptMass : (∑ i, (keptGlued i).length) = ∑ i, (kept i).length :=
      Fintype.sum_equiv index _ _ (fun _ => rfl)
    have oldMass : (∑ i, (glued i).length) = ∑ i, (paths i).length :=
      Fintype.sum_equiv index _ _ (fun i => by simp only [paths, Equiv.symm_apply_apply])
    change 7 * (∑ i, (keptGlued i).length) < 6 * (∑ i, (glued i).length) at loss
    rwa [keptMass, oldMass] at loss

end OnlineReachabilityPreservers
