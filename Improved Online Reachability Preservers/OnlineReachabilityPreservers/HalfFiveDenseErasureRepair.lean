import OnlineReachabilityPreservers.HalfFiveCombinedBudgetEquivalence
import OnlineReachabilityPreservers.HalfFiveDenseOmissionAudit

/-! One preliminary incidence erasure in each dense repair tile. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph
open scoped BigOperators Prod.Lex

/-- Delete the first label of the first row. Only the reverse pair
between the second and third rows remains. -/
def omittedTileAfterErasure : Fin 3 → List (Fin 5) := ![[0], [0,4,1,2,3], [3,2,1,0]]

private local instance erasedTileBeforeDecidable {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (BeforeIn rows i x y) := by
  unfold BeforeIn
  infer_instance

private local instance erasedTileOppositeDecidable (x : Fin 5) (i j : Fin 3) :
    Decidable (OppositeAtVertex omittedTileAfterErasure x i j) := by
  unfold OppositeAtVertex
  infer_instance

private theorem erasedTileUnique : UniqueOppositePartnersAtVertices omittedTileAfterErasure := by
  change ∀ (x : Fin 5) (i j k : Fin 3), OppositeAtVertex omittedTileAfterErasure x i j →
    OppositeAtVertex omittedTileAfterErasure x i k → j = k
  decide +kernel

private theorem erasedTileSub (i : Fin 3) : (omittedTileAfterErasure i).Sublist (omittedTileRows i) := by
  fin_cases i <;> decide

private theorem erasedTileMass : (∑ i, (omittedTileAfterErasure i).length) = 10 := by
  decide +kernel

private theorem erasedTileLengths (i : Fin 3) : 1 ≤ (omittedTileAfterErasure i).length ∧
    (omittedTileAfterErasure i).length ≤ 5 := by
  fin_cases i <;> decide

private theorem erasedTileDegrees (x : Fin 5) :
    let d := (occurrences (fun i => (omittedTileAfterErasure i).toFinset) x).card
    1 ≤ d ∧ d ≤ 3 := by
  fin_cases x <;> decide +kernel

noncomputable section

attribute [local instance] denseMarkGroupFintype denseMarkGroupOrder denseVertexOrder

private abbrev ErasureRowCount (s w : ℕ) := Fintype.card (OmittedTileOuterRow s w)

private def erasureRowOrder (s w : ℕ) : Fin (ErasureRowCount s w) ≃o OmittedTileOuterRow s w :=
  Fintype.orderIsoFinOfCardEq _ rfl

private abbrev ErasureInnerRows (s : ℕ) := supportTemplateRows omittedTileAfterErasure (omittedTileLabelMap s)

private def erasureOuterRows (s w : ℕ) : OmittedTileOuterRow s w → List (OmittedTileOuterVertex s w) :=
  rectangularLayeredRows (ErasureInnerRows s)

/-- Independently make the same one-cell erasure in each nested tile. -/
def omittedTileIndexedAfterErasure (s w : ℕ) : Fin (ErasureRowCount s w) → List (OmittedTileOuterVertex s w) :=
  erasureOuterRows s w ∘ erasureRowOrder s w

private theorem erasureLabelMap_covered (s : ℕ) (g : Fin (omittedTileOwnerCount s)) (x : Fin 5) :
    omittedTileLabelMap s g x ∈ rectangularOwnerSupport (omittedTileOwner s g) :=
  (rectangularOwnerSupport_at_color _ _ _).mpr rfl

private theorem erasureInnerSupport_girth (s : ℕ) :
    (4 : ℕ∞) < (pathIncidenceGraph (rectangularOwnerSupport ∘ omittedTileOwner s)).egirth := by
  refine (show (4 : ℕ∞) ≤ 10 by decide).trans_lt ((rectangularOwnerSupport_egirth s 5 10 (by decide)).trans_le
    (pathIncidenceGraph_egirth_le_of_embedding (omittedTileOwner s) id
      (Fintype.equivFin (OmittedTileInnerOwner s)).symm.injective Function.injective_id ?_))
  intro _ _ on
  exact on

private theorem erasureOuter_spec (s w : ℕ) :
    (∀ i, (erasureOuterRows s w i).Sublist (omittedTileDenseRows s w i)) ∧
      UniqueOppositePartnersAtVertices (erasureOuterRows s w) ∧
      10*(∑ i, (omittedTileDenseRows s w i).length) ≤ 11*(∑ i, (erasureOuterRows s w i).length) :=
  supportTemplateRows_layered_partner_repair (fun i => (omittedTile_valid.2 i).2)
    (erasureLabelMap_covered s) (erasureInnerSupport_girth s) (by decide)
    erasedTileSub erasedTileUnique (by rw [omittedTile_mass,erasedTileMass])

private theorem indexedAfterErasure_sub (s w : ℕ) (i : Fin (ErasureRowCount s w)) :
    (omittedTileIndexedAfterErasure s w i).Sublist (omittedTileIndexedRows s w i) :=
  (erasureOuter_spec s w).1 (erasureRowOrder s w i)

private theorem indexedAfterErasure_unique (s w : ℕ) :
    UniqueOppositePartnersAtVertices (omittedTileIndexedAfterErasure s w) := by
  intro x i j k hj hk
  apply (erasureRowOrder s w).injective
  exact (erasureOuter_spec s w).2.1 (show OppositeAtVertex (erasureOuterRows s w) x _ _ from hj)
    (show OppositeAtVertex (erasureOuterRows s w) x _ _ from hk)

private theorem indexedAfterErasure_simple (s w : ℕ) (i : Fin (ErasureRowCount s w)) :
    (omittedTileIndexedAfterErasure s w i).Nodup := by
  exact rectangularLayeredRows_simple (fun j =>
    ((erasedTileSub (finProdFinEquiv.symm j).2).nodup (omittedTile_valid.2 _).2).map
      (omittedTileLabelMap s _).injective) (erasureRowOrder s w i)

private abbrev erasureScale (s w : ℕ) := (w * Fintype.card (RectangularSupportGroup w (omittedTileOwnerCount s*3) 10)) *
  omittedTileOwnerCount s

private theorem indexedErasure_mass (s w : ℕ) :
    (∑ i, (omittedTileIndexedRows s w i).length) = 11 * erasureScale s w ∧
      (∑ i, (omittedTileIndexedAfterErasure s w i).length) = 10 * erasureScale s w := by
  constructor
  · calc
      _ = ∑ i, (omittedTileDenseRows s w i).length :=
        Fintype.sum_equiv (erasureRowOrder s w).toEquiv _ _ (fun _ => rfl)
      _ = _ := by
        rw [omittedTileDenseRows,rectangularLayeredRows_mass,supportTemplateRows_total_length,omittedTile_mass]
        unfold erasureScale
        ring
  · calc
      _ = ∑ i, (erasureOuterRows s w i).length :=
        Fintype.sum_equiv (erasureRowOrder s w).toEquiv _ _ (fun _ => rfl)
      _ = _ := by
        rw [erasureOuterRows,ErasureInnerRows,rectangularLayeredRows_mass,supportTemplateRows_total_length,erasedTileMass]
        unfold erasureScale
        ring

/-- One erasure per tile passes the combined test with no residual
component omissions and protects every retained incidence. -/
theorem omittedTileIndexedAfterErasure_passes_budget (s w : ℕ) :
    let rows := omittedTileIndexedRows s w
    let kept := omittedTileIndexedAfterErasure s w
    let M := ∑ i, (rows i).length
    let K := ∑ i, (kept i).length
    (∀ i, (kept i).Sublist (rows i)) ∧ 10*M = 11*K ∧
      ∃ marks : Fin (ErasureRowCount s w) → OmittedTileOuterVertex s w → Option (Fin (ErasureRowCount s w)),
        MarkedOppositeCohorts kept marks ∧ (∀ i x, marks i x ≠ none) ∧
          120*(M-K) ≤ M + 80*protectedIncidenceCount kept marks := by
  dsimp only
  have decEq : (fun a b => LinearOrder.toDecidableEq a b : DecidableEq (OmittedTileOuterVertex s w)) =
      (inferInstance : DecidableEq (OmittedTileOuterVertex s w)) := Subsingleton.elim _ _
  have unique : @UniqueOppositePartnersAtVertices _ _ (fun a b => LinearOrder.toDecidableEq a b)
      (omittedTileIndexedAfterErasure s w) :=
    Eq.mpr (congrArg (fun d => @UniqueOppositePartnersAtVertices _ _ d (omittedTileIndexedAfterErasure s w)) decEq)
      (indexedAfterErasure_unique s w)
  obtain ⟨marks,matched,all⟩ := exists_fully_marked_of_uniqueOppositePartners unique
  have protectedMass := protectedIncidenceCount_eq_mass_of_fully_marked (indexedAfterErasure_simple s w) (fun i x _ => all i x)
  obtain ⟨mass,retained⟩ := indexedErasure_mass s w
  refine ⟨indexedAfterErasure_sub s w,by rw [mass,retained]; ring,marks,?_,all,?_⟩
  · exact Eq.mp (congrArg (fun d => @MarkedOppositeCohorts _ _ d (omittedTileIndexedAfterErasure s w) marks) decEq) matched
  · have transported := Eq.mp (congrArg (fun d => @protectedIncidenceCount _ d _
        (omittedTileIndexedAfterErasure s w) marks = ∑ i, (omittedTileIndexedAfterErasure s w i).length) decEq)
        protectedMass
    rw [transported,mass,retained]
    omega


private def erasureOwnerOfColor (s : ℕ) (v : OmittedTileInnerVertex s) (a : Fin s) : OmittedTileInnerOwner s :=
  (a, reducedWordPermutation (finProdFinEquiv (a,v.1)) * v.2)

private theorem innerErasure_membership {s : ℕ} (v : OmittedTileInnerVertex s)
    (g : Fin (omittedTileOwnerCount s)) (r : Fin 3) :
    v ∈ ErasureInnerRows s (finProdFinEquiv (g,r)) ↔
      v.1 ∈ omittedTileAfterErasure r ∧
        omittedTileOwner s g = erasureOwnerOfColor s v (omittedTileOwner s g).1 := by
  simp only [ErasureInnerRows,supportTemplateRows,Equiv.symm_apply_apply,List.mem_map]
  constructor
  · rintro ⟨x,on,eq⟩
    have color : x = v.1 := congrArg Prod.fst eq
    subst x
    have supported : v ∈ rectangularOwnerSupport (omittedTileOwner s g) :=
      eq ▸ erasureLabelMap_covered s g _
    exact ⟨on,Prod.ext rfl ((rectangularOwnerSupport_at_owner_color _ _ _ _).mp supported)⟩
  · rintro ⟨on,own⟩
    have supported : v ∈ rectangularOwnerSupport (omittedTileOwner s g) :=
      (rectangularOwnerSupport_at_owner_color _ _ _ _).mpr (congrArg Prod.snd own)
    refine ⟨v.1,on,Prod.ext rfl ?_⟩
    exact ((rectangularOwnerSupport_at_color _ _ _).mp supported).symm

private theorem innerErasure_degree (s : ℕ) (v : OmittedTileInnerVertex s) :
    (occurrences (fun i => (ErasureInnerRows s i).toFinset) v).card =
      s * (occurrences (fun i => (omittedTileAfterErasure i).toFinset) v.1).card := by
  classical
  let localSlots := {r : Fin 3 // v.1 ∈ omittedTileAfterErasure r}
  let globalSlots := {i : Fin (omittedTileOwnerCount s*3) // v ∈ ErasureInnerRows s i}
  let applyOwner (a : Fin s) : Fin (omittedTileOwnerCount s) := (omittedTileOwner s).symm (erasureOwnerOfColor s v a)
  let transport (p : Fin s × localSlots) : globalSlots :=
    ⟨finProdFinEquiv (applyOwner p.1,p.2.val),(innerErasure_membership v _ _).mpr
      ⟨p.2.property, by
        simp only [applyOwner,Equiv.apply_symm_apply]
        rfl⟩⟩
  have injective : Function.Injective transport := by
    intro a b eq
    have two : (applyOwner a.1,a.2.val) = (applyOwner b.1,b.2.val) :=
      finProdFinEquiv.injective (congrArg Subtype.val eq)
    have sameOwner := (omittedTileOwner s).symm.injective (congrArg Prod.fst two)
    exact Prod.ext (congrArg (fun a : OmittedTileInnerOwner s => a.1) sameOwner) (Subtype.ext (congrArg Prod.snd two))
  have surjective : Function.Surjective transport := by
    rintro ⟨i,on⟩
    obtain ⟨⟨g,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨present,own⟩ := (innerErasure_membership v g r).mp on
    refine ⟨((omittedTileOwner s g).1,⟨r,present⟩),Subtype.ext ?_⟩
    apply congrArg (fun j => finProdFinEquiv (j,r))
    exact ((omittedTileOwner s).symm_apply_apply g).symm.trans (congrArg (omittedTileOwner s).symm own) |>.symm
  have localCard : Fintype.card localSlots = (occurrences (fun i => (omittedTileAfterErasure i).toFinset) v.1).card :=
    Fintype.card_of_subtype _ (fun r => by simp [mem_occurrences])
  have globalCard : Fintype.card globalSlots = (occurrences (fun i => (ErasureInnerRows s i).toFinset) v).card :=
    Fintype.card_of_subtype _ (fun i => by simp [mem_occurrences])
  rw [← globalCard,← localCard,← Fintype.card_congr (Equiv.ofBijective transport ⟨injective,surjective⟩),
    Fintype.card_prod,Fintype.card_fin]

private theorem indexedErasure_degree (s w : ℕ) (v : OmittedTileOuterVertex s w) :
    (occurrences (fun i => (omittedTileIndexedAfterErasure s w i).toFinset) v).card =
      s * (occurrences (fun r => (omittedTileAfterErasure r).toFinset) v.2.1).card := by
  let order := erasureRowOrder s w
  have same : (occurrences (fun i => (omittedTileIndexedAfterErasure s w i).toFinset) v).map
      order.toEquiv.toEmbedding = occurrences (fun i => (erasureOuterRows s w i).toFinset) v := by
    ext j
    simp only [mem_map,mem_occurrences,List.mem_toFinset,omittedTileIndexedAfterErasure,Function.comp_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i,on,eq⟩ => eq ▸ on,
      fun on => ⟨order.symm j,by simpa only [order,OrderIso.apply_symm_apply] using on,order.apply_symm_apply j⟩⟩
  rw [← card_map order.toEquiv.toEmbedding,same]
  obtain ⟨a,z⟩ := v
  rw [erasureOuterRows,rectangularLayeredRows_occurrences,card_map,innerErasure_degree]


private abbrev erasureGroupProduct (s w : ℕ) := Fintype.card (OmittedTileInnerGroup s) *
  Fintype.card (RectangularSupportGroup w (omittedTileOwnerCount s*3) 10)

private theorem erasureScale_factored (s w : ℕ) : erasureScale s w = s*w*erasureGroupProduct s w := by
  simp only [erasureScale,erasureGroupProduct,omittedTileOwnerCount,OmittedTileInnerOwner,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem erasureVertexCount (s w : ℕ) :
    Fintype.card (OmittedTileOuterVertex s w) = 5*w*erasureGroupProduct s w := by
  simp only [OmittedTileOuterVertex,LayeredOwner,OmittedTileInnerVertex,erasureGroupProduct,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem erasureRowCount (s w : ℕ) : ErasureRowCount s w = 3*s*erasureGroupProduct s w := by
  change Fintype.card (OmittedTileOuterRow s w) = _
  rw [Fintype.card_congr (ofLex : OmittedTileOuterRow s w ≃ _)]
  simp only [omittedTileOwnerCount,OmittedTileInnerOwner,erasureGroupProduct,Fintype.card_prod,Fintype.card_fin]
  ring

private theorem erasureMeans {s w : ℕ} (sPos : 0 < s) (wPos : 0 < w) :
    let M : ℝ := (∑ i, (omittedTileIndexedRows s w i).length : ℕ)
    M / (Fintype.card (OmittedTileOuterVertex s w) : ℝ) = 11*(s:ℝ)/5 ∧
      M / (ErasureRowCount s w : ℝ) = 11*(w:ℝ)/3 := by
  have H : 0 < erasureGroupProduct s w :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨1⟩) (Fintype.card_pos_iff.mpr ⟨1⟩)
  have h : 0 < (erasureGroupProduct s w : ℝ) := by exact_mod_cast H
  have sw : 0 < (s:ℝ) := by exact_mod_cast sPos
  have ww : 0 < (w:ℝ) := by exact_mod_cast wPos
  dsimp only
  rw [(indexedErasure_mass s w).1,erasureScale_factored,erasureVertexCount,erasureRowCount]
  push_cast
  constructor
  · rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  · rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring

/-- The same ten-cell repair satisfies both degree caps and both path
length caps against the unmodified family's original averages. -/
theorem omittedTileIndexedAfterErasure_frozenCaps {s w : ℕ} (sPos : 0 < s) (wPos : 0 < w) :
    frozenListCaps (Fintype.card (OmittedTileOuterVertex s w)) (ErasureRowCount s w)
      (∑ i, (omittedTileIndexedRows s w i).length) (omittedTileIndexedAfterErasure s w) := by
  have means := erasureMeans sPos wPos
  dsimp only at means
  constructor
  · intro v
    rw [indexedErasure_degree, mul_comm (4:ℝ),div_mul_eq_div_div,mul_div_assoc,means.1]
    let d := (occurrences (fun r => (omittedTileAfterErasure r).toFinset) v.2.1).card
    have low : (1:ℝ) ≤ d := by exact_mod_cast (erasedTileDegrees v.2.1).1
    have high : (d:ℝ) ≤ 3 := by exact_mod_cast (erasedTileDegrees v.2.1).2
    have sNonneg : 0 ≤ (s:ℝ) := Nat.cast_nonneg s
    push_cast
    change 11*(s:ℝ)/5/4 ≤ (s:ℝ)*d ∧ (s:ℝ)*d ≤ 4*(11*(s:ℝ)/5)
    constructor
    · linarith [mul_le_mul_of_nonneg_left low sNonneg]
    · linarith [mul_le_mul_of_nonneg_left high sNonneg]
  · intro i
    let r := (finProdFinEquiv.symm (ofLex (erasureRowOrder s w i)).1).2
    have length : (omittedTileIndexedAfterErasure s w i).length = w*(omittedTileAfterErasure r).length := by
      rw [omittedTileIndexedAfterErasure,Function.comp_apply,erasureOuterRows,rectangularLayeredRows_length]
      simp only [ErasureInnerRows,supportTemplateRows,List.length_map,r]
    rw [length,mul_comm (4:ℝ),div_mul_eq_div_div,mul_div_assoc,means.2]
    have low : (1:ℝ) ≤ (omittedTileAfterErasure r).length := by exact_mod_cast (erasedTileLengths r).1
    have high : ((omittedTileAfterErasure r).length:ℝ) ≤ 5 := by exact_mod_cast (erasedTileLengths r).2
    have wNonneg : 0 ≤ (w:ℝ) := Nat.cast_nonneg w
    push_cast
    constructor
    · linarith [mul_le_mul_of_nonneg_left low wNonneg]
    · linarith [mul_le_mul_of_nonneg_left high wNonneg]

end

end OnlineReachabilityPreservers.SourceAudit
