import OnlineReachabilityPreservers.HalfFiveReciprocalBlockRepair
import OnlineReachabilityPreservers.LayeredOppositePartnerRepair

/-! Dense ordered copies of the half-five reciprocal repair tile. -/

namespace OnlineReachabilityPreservers.SourceAudit

open scoped BigOperators Prod.Lex

private local instance tileBeforeDecidable {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

private local instance tileOppositeDecidable (rows : Fin 3 → List (Fin 5)) (x : Fin 5)
    (i j : Fin 3) : Decidable (OppositeAtVertex rows x i j) := by
  unfold OppositeAtVertex
  infer_instance

private theorem tileRepairUnique : UniqueOppositePartnersAtVertices omittedTileJointRows := by
  change ∀ (x : Fin 5) (i j k : Fin 3), OppositeAtVertex omittedTileJointRows x i j →
    OppositeAtVertex omittedTileJointRows x i k → j = k
  decide +kernel

private theorem tileRepairSub (i : Fin 3) : (omittedTileJointRows i).Sublist (omittedTileRows i) := by
  fin_cases i <;> decide

private theorem tileSimple (i : Fin 3) : (omittedTileRows i).Nodup := by
  fin_cases i <;> decide

private theorem tileNonempty (i : Fin 3) : omittedTileRows i ≠ [] := by
  fin_cases i <;> decide

noncomputable section

local instance rectangularFintype (w q r : ℕ) : Fintype (RectangularSupportGroup w q r) := by
  classical
  let _ := Fintype.ofFinite (ReducedWordBall (w*q) r)
  exact inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall (w*q) r)))

local instance rectangularOrder (w q r : ℕ) : LinearOrder (RectangularSupportGroup w q r) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin (RectangularSupportGroup w q r)).injective

abbrev OmittedTileInnerGroup (s : ℕ) := RectangularSupportGroup s 5 10
abbrev OmittedTileInnerOwner (s : ℕ) := Fin s × OmittedTileInnerGroup s
abbrev OmittedTileInnerVertex (s : ℕ) := Fin 5 × OmittedTileInnerGroup s
abbrev omittedTileOwnerCount (s : ℕ) := Fintype.card (OmittedTileInnerOwner s)

def omittedTileOwner (s : ℕ) := (Fintype.equivFin (OmittedTileInnerOwner s)).symm

def omittedTileLabelMap (s : ℕ) (g : Fin (omittedTileOwnerCount s)) :
    Fin 5 ↪ OmittedTileInnerVertex s where
  toFun c := (c, reducedWordPermutation (finProdFinEquiv ((omittedTileOwner s g).1,c)) *
    (omittedTileOwner s g).2)
  inj' := fun _ _ same => congrArg Prod.fst same

private theorem omittedTileLabelMap_covered (s : ℕ) (g) (x) :
    omittedTileLabelMap s g x ∈ rectangularOwnerSupport (omittedTileOwner s g) :=
  (rectangularOwnerSupport_at_color _ _ _).mpr rfl

private theorem omittedTileInner_girth (s : ℕ) :
    (10 : ℕ∞) < (pathIncidenceGraph (rectangularOwnerSupport ∘ omittedTileOwner s)).egirth := by
  refine (rectangularOwnerSupport_egirth s 5 10 (by decide)).trans_le
    (pathIncidenceGraph_egirth_le_of_embedding (omittedTileOwner s) id
      (Fintype.equivFin (OmittedTileInnerOwner s)).symm.injective Function.injective_id ?_)
  intro _ _ present
  exact present

abbrev OmittedTileOuterRow (s w : ℕ) := LayeredRow w (omittedTileOwnerCount s * 3) 10
abbrev OmittedTileOuterVertex (s w : ℕ) :=
  LayeredOwner w (omittedTileOwnerCount s * 3) 10 × OmittedTileInnerVertex s

def omittedTileDenseRows (s w : ℕ) : OmittedTileOuterRow s w → List (OmittedTileOuterVertex s w) :=
  rectangularLayeredRows (supportTemplateRows omittedTileRows (omittedTileLabelMap s))

def omittedTileDenseRepair (s w : ℕ) : OmittedTileOuterRow s w → List (OmittedTileOuterVertex s w) :=
  rectangularLayeredRows (supportTemplateRows omittedTileJointRows (omittedTileLabelMap s))

theorem omittedTileDenseRepair_spec (s w : ℕ) :
    (∀ i, (omittedTileDenseRepair s w i).Sublist (omittedTileDenseRows s w i)) ∧
      UniqueOppositePartnersAtVertices (omittedTileDenseRepair s w) ∧
      9 * (∑ i, (omittedTileDenseRows s w i).length) ≤
        11 * (∑ i, (omittedTileDenseRepair s w i).length) := by
  exact supportTemplateRows_layered_partner_repair tileSimple (omittedTileLabelMap_covered s)
    ((by decide : (4 : ℕ∞) ≤ 10).trans_lt (omittedTileInner_girth s)) (by decide)
    tileRepairSub tileRepairUnique (by rw [omittedTile_mass,omittedTileJointRows_mass])

private theorem innerRows_nonempty (s : ℕ) (i : Fin (omittedTileOwnerCount s*3)) :
    supportTemplateRows omittedTileRows (omittedTileLabelMap s) i ≠ [] :=
  fun eq => tileNonempty (finProdFinEquiv.symm i).2 (List.map_eq_nil_iff.mp eq)

theorem omittedTileDenseRows_distinct (s w : ℕ) (wide : 2 ≤ w) :
    Function.Injective (omittedTileDenseRows s w) := by
  exact rectangularLayeredRows_distinct (innerRows_nonempty s) wide (by decide)

theorem omittedTileDenseRows_halfFree (s w : ℕ) : HalfBridgeFree (BeforeIn (omittedTileDenseRows s w)) 5 := by
  apply rectangularLayeredRows_halfFree _ _ (by decide) (by decide)
  · intro i
    exact (tileSimple (finProdFinEquiv.symm i).2).map (omittedTileLabelMap s _).injective
  · exact supportTemplateRows_halfFree omittedTileRows (omittedTileLabelMap s)
      (rectangularOwnerSupport ∘ omittedTileOwner s) tileSimple (omittedTileRows_halfFree 5)
      (omittedTileLabelMap_covered s) (omittedTileInner_girth s)

private abbrev omittedTileScale (s w : ℕ) := Fintype.card (OmittedTileInnerGroup s) *
  Fintype.card (RectangularSupportGroup w (omittedTileOwnerCount s*3) 10)

private theorem omittedTileScale_pos (s w : ℕ) : 0 < omittedTileScale s w :=
  Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨1⟩) (Fintype.card_pos_iff.mpr ⟨1⟩)

private theorem omittedTileDense_vertexCount (s w : ℕ) :
    Fintype.card (OmittedTileOuterVertex s w) = 5 * w * omittedTileScale s w := by
  simp only [OmittedTileOuterVertex,LayeredOwner,OmittedTileInnerVertex,Fintype.card_prod,Fintype.card_fin]
  simp only [omittedTileScale,omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem omittedTileDense_rowCount (s w : ℕ) :
    Fintype.card (OmittedTileOuterRow s w) = 3 * s * omittedTileScale s w := by
  rw [Fintype.card_congr (ofLex : OmittedTileOuterRow s w ≃ _)]
  simp only [omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  simp only [omittedTileScale,omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem omittedTileDense_mass (s w : ℕ) :
    (∑ i, (omittedTileDenseRows s w i).length) = 11 * s * w * omittedTileScale s w := by
  rw [omittedTileDenseRows,rectangularLayeredRows_mass,supportTemplateRows_total_length,omittedTile_mass]
  simp only [omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  simp only [omittedTileScale,omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  ring

/-- The two original averages can be raised independently by increasing
the number of inner owner colors and the outer width. -/
theorem omittedTileDenseRows_widths (B s w : ℕ) (sLarge : 5*B ≤ 11*s) (wLarge : 3*B ≤ 11*w) :
    let n := Fintype.card (OmittedTileOuterVertex s w)
    let p := Fintype.card (OmittedTileOuterRow s w)
    let M := ∑ i, (omittedTileDenseRows s w i).length
    B*n ≤ M ∧ B*p ≤ M := by
  dsimp only
  rw [omittedTileDense_vertexCount,omittedTileDense_rowCount,omittedTileDense_mass]
  constructor
  · convert Nat.mul_le_mul_right (w*omittedTileScale s w) sLarge using 1 <;> ring
  · convert Nat.mul_le_mul_right (s*omittedTileScale s w) wLarge using 1 <;> ring

/-- Each tile occurrence contributes eleven original and nine retained
incidences. Positive widths give positive total mass. -/
theorem omittedTileDenseRepair_exact (s w : ℕ) (sPositive : 0 < s) (wPositive : 0 < w) :
    let M := ∑ i, (omittedTileDenseRows s w i).length
    let K := ∑ i, (omittedTileDenseRepair s w i).length
    0 < M ∧ 9*M = 11*K := by
  have keptMass : (∑ i, (omittedTileDenseRepair s w i).length) = 9*s*w*omittedTileScale s w := by
    rw [omittedTileDenseRepair,rectangularLayeredRows_mass,supportTemplateRows_total_length,
      omittedTileJointRows_mass]
    simp only [omittedTileScale,omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
    ring
  dsimp only
  rw [omittedTileDense_mass,keptMass]
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) sPositive) wPositive)
    (omittedTileScale_pos s w), by ring⟩

/-- These are literal distinct nonempty simple rows, with half-five
exclusion and a repair keeping exactly nine of every eleven incidences. -/
theorem omittedTileDenseRows_and_repair (s w B : ℕ) (sPositive : 0 < s) (wide : 2 ≤ w)
    (sLarge : 5*B ≤ 11*s) (wLarge : 3*B ≤ 11*w) :
    let n := Fintype.card (OmittedTileOuterVertex s w)
    let p := Fintype.card (OmittedTileOuterRow s w)
    let rows := omittedTileDenseRows s w
    let kept := omittedTileDenseRepair s w
    let M := ∑ i, (rows i).length
    let K := ∑ i, (kept i).length
    B*n ≤ M ∧ B*p ≤ M ∧ Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ rows i ≠ []) ∧ HalfBridgeFree (BeforeIn rows) 5 ∧
      (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧ 0 < M ∧ 9*M = 11*K := by
  obtain ⟨nBound,pBound⟩ := omittedTileDenseRows_widths B s w sLarge wLarge
  obtain ⟨sub,unique,_⟩ := omittedTileDenseRepair_spec s w
  refine ⟨nBound,pBound,omittedTileDenseRows_distinct s w wide,?_,omittedTileDenseRows_halfFree s w,
    sub,unique,omittedTileDenseRepair_exact s w sPositive (by omega)⟩
  intro i
  refine ⟨rectangularLayeredRows_simple (fun j => (tileSimple (finProdFinEquiv.symm j).2).map
    (omittedTileLabelMap s _).injective) i, List.length_pos_iff.mp ?_⟩
  rw [omittedTileDenseRows,rectangularLayeredRows_length]
  exact Nat.mul_pos (by omega) (List.length_pos_iff.mpr (innerRows_nonempty s (ofLex i).1))

end

end OnlineReachabilityPreservers.SourceAudit
