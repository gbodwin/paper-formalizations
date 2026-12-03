import OnlineReachabilityPreservers.FullSevenExtensionCharge
import OnlineReachabilityPreservers.FullSevenArbitraryReturns

/-! A shared start can cost less than choosing the cheaper endpoint of
each crossed return separately. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
local notation "Before" => BeforeIn
local instance decidableGroupedChargeBefore {I V : Type*} [DecidableEq V]
    (rows : I → List V) (i : I) (x y : V) : Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

def groupedExtensionAuditParents : Fin 7 → List (Fin 13) :=
  ![[0,1,2,3,4,5,6,7,8,9],[9,10],[10,0],[9,11],[11,3],[9,12],[12,0]]

def groupedExtensionAuditPieces : Fin 9 → List (Fin 13) :=
  ![[0,1,2],[3,4,5],[6,7,8,9],[9,10],[10,0],[9,11],[11,3],[9,12],[12,0]]

def groupedExtensionAuditParent : Fin 9 → Fin 7 := ![0,0,0,1,2,3,4,5,6]

private def groupedExtensionAuditPairs : Finset ((Fin 9 × Fin 13) × (Fin 9 × Fin 13)) :=
  {((2,9),(0,0)),((2,9),(1,3))}

/-- There are three detours and only two ordered endpoint pairs. -/
theorem groupedExtensionAudit_pairs :
    extendibleCrossingPairs groupedExtensionAuditParents groupedExtensionAuditPieces groupedExtensionAuditParent =
      groupedExtensionAuditPairs := by
  have onMain : ∀ i j : Fin 9, i ≠ j → groupedExtensionAuditParent i = groupedExtensionAuditParent j →
      groupedExtensionAuditParent i = 0 := by decide
  have beginDetour : ∀ (i a : Fin 9) (x z : Fin 13), groupedExtensionAuditParent i = 0 →
      groupedExtensionAuditParent a ≠ 0 → x ∈ groupedExtensionAuditPieces i →
      Before groupedExtensionAuditPieces a x z → i = 2 ∧ x = 9 ∧ (z = 10 ∨ z = 11 ∨ z = 12) := by decide
  have finishDetour : ∀ (j c : Fin 9) (y z : Fin 13), groupedExtensionAuditParent j = 0 →
      groupedExtensionAuditParent c ≠ 0 → y ∈ groupedExtensionAuditPieces j →
      (z = 10 ∨ z = 11 ∨ z = 12) → Before groupedExtensionAuditPieces c z y →
      (j = 0 ∧ y = 0) ∨ (j = 1 ∧ y = 3) := by decide
  ext e
  rcases e with ⟨⟨i,x⟩,⟨j,y⟩⟩
  simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨apart,same,_,⟨u,first⟩,⟨w,last⟩,a,c,z,aOther,cOther,_,inward,outward⟩
    have atMain := onMain i j apart same
    obtain ⟨rfl,rfl,via⟩ := beginDetour i a x z atMain (atMain ▸ aOther.symm) first.2.1 inward
    rcases finishDetour j c y z (same.symm.trans atMain) (atMain ▸ cOther.symm) last.1 via outward
      with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · simp only [groupedExtensionAuditPairs,mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩)
    · exact ⟨by decide,by decide,by decide,⟨6,by decide⟩,⟨1,by decide⟩,
        3,4,10,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,⟨6,by decide⟩,⟨4,by decide⟩,
        5,6,11,by decide,by decide,by decide,by decide,by decide⟩

/-- Separate cheaper-side charges sum to four. Sharing the selected
prefix on the last piece pays three for both pairs. -/
theorem groupedExtensionAudit_costs :
    (∑ e ∈ extendibleCrossingPairs groupedExtensionAuditParents groupedExtensionAuditPieces groupedExtensionAuditParent,
      min ((groupedExtensionAuditPieces e.1.1).idxOf e.1.2)
        ((groupedExtensionAuditPieces e.2.1).length - ((groupedExtensionAuditPieces e.2.1).idxOf e.2.2 + 1))) = 4 ∧
    groupedExtensionCharge groupedExtensionAuditParents groupedExtensionAuditPieces
        groupedExtensionAuditParent groupedExtensionAuditParent = 3 := by
  unfold groupedExtensionCharge
  rw [groupedExtensionAudit_pairs]
  decide

/-- Accounting by intervals also handles overlap within one piece and
ignores nominations of labels outside the piece. -/
theorem groupedExtensionAudit_overlap :
    let rows : Fin 1 → List (Fin 6) := fun _ => [0,1,2,3,4]
    let starts : Finset (Fin 1 × Fin 6) := {(0,1),(0,3),(0,5)}
    let ends : Finset (Fin 1 × Fin 6) := {(0,1),(0,3)}
    extensionPrefixLength rows starts 0 = 3 ∧ extensionSuffixLength rows ends 0 = 3 ∧
      (crossedExtensionDeletions rows starts ends).card = 5 := by
  decide

private theorem fullFree_of_private_return_relabel {a b r : ℕ}
    (paths : Fin r → List (Fin (a+b))) (lo hi : Fin b → Fin a) (ordered : ∀ e, lo e < hi e)
    (rows : Fin r → Option (Fin b × Bool)) (different : Function.Injective rows)
    (simple : ∀ i, (paths i).Nodup)
    (all : ∀ i, (paths i).map finSumFinEquiv.symm = privateReturnRows lo hi (rows i))
    (cutoff : ℕ) : BridgeFree (Before paths) cutoff := by
  let labels : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  intro size _
  refine ⟨fun bridge => (privateReturnRows_no_bridge ordered size).false ?_⟩
  have mapped : Bridge (Before (fun i => (paths i).map labels.symm)) size :=
    bridge.mapVertices labels.symm labels.symm.injective
      (fun i _ _ step => listBefore_map labels.symm ((simple i).map labels.symm.injective) step)
  exact mapped.mapPaths rows different (fun i _ _ step => by simpa only [BeforeIn,labels,all] using step)

/-- The cost separation occurs on parent rows excluding every full bridge. -/
theorem groupedExtensionAuditParents_fullFree (cutoff : ℕ) :
    BridgeFree (Before groupedExtensionAuditParents) cutoff := by
  let lo : Fin 3 → Fin 10 := ![0,3,0]
  let hi : Fin 3 → Fin 10 := ![9,9,9]
  let rows : Fin 7 → Option (Fin 3 × Bool) :=
    ![none,some (0,false),some (0,true),some (1,false),some (1,true),some (2,false),some (2,true)]
  exact fullFree_of_private_return_relabel groupedExtensionAuditParents lo hi (by decide)
    rows (by decide) (by decide) (by decide) cutoff


def refinedExtensionAuditParents : Fin 5 → List (Fin 14) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11],[7,12],[12,0],[11,13],[13,4]]

def refinedExtensionAuditPieces : Fin 8 → List (Fin 14) :=
  ![[0,1,2,3],[4,5],[6,7],[8,9,10,11],[7,12],[12,0],[11,13],[13,4]]

def refinedExtensionAuditParent : Fin 8 → Fin 5 := ![0,0,0,0,1,2,3,4]

def refinedExtensionAuditGroup : Fin 8 → Fin 6 := ![0,1,0,1,2,3,4,5]

private def refinedExtensionAuditPairs : Finset ((Fin 8 × Fin 14) × (Fin 8 × Fin 14)) :=
  {((2,7),(0,0)),((3,11),(1,4))}

theorem refinedExtensionAudit_pairs :
    extendibleCrossingPairs refinedExtensionAuditParents refinedExtensionAuditPieces refinedExtensionAuditParent =
      refinedExtensionAuditPairs := by
  have onMain : ∀ i j : Fin 8, i ≠ j → refinedExtensionAuditParent i = refinedExtensionAuditParent j →
      refinedExtensionAuditParent i = 0 := by decide
  have beginDetour : ∀ (i a : Fin 8) (x z : Fin 14), refinedExtensionAuditParent i = 0 →
      refinedExtensionAuditParent a ≠ 0 → x ∈ refinedExtensionAuditPieces i →
      Before refinedExtensionAuditPieces a x z →
      (i = 2 ∧ x = 7 ∧ z = 12) ∨ (i = 3 ∧ x = 11 ∧ z = 13) := by decide
  have finishFirst : ∀ (j c : Fin 8) (y : Fin 14), refinedExtensionAuditParent j = 0 →
      y ∈ refinedExtensionAuditPieces j → Before refinedExtensionAuditPieces c 12 y → j = 0 ∧ y = 0 := by decide
  have finishSecond : ∀ (j c : Fin 8) (y : Fin 14), refinedExtensionAuditParent j = 0 →
      y ∈ refinedExtensionAuditPieces j → Before refinedExtensionAuditPieces c 13 y → j = 1 ∧ y = 4 := by decide
  ext e
  rcases e with ⟨⟨i,x⟩,⟨j,y⟩⟩
  simp only [extendibleCrossingPairs,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨apart,same,_,⟨u,first⟩,⟨w,last⟩,a,c,z,aOther,_,_,inward,outward⟩
    have atMain := onMain i j apart same
    have atMainJ := same.symm.trans atMain
    rcases beginDetour i a x z atMain (atMain ▸ aOther.symm) first.2.1 inward
      with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := finishFirst j c y atMainJ last.1 outward
      decide
    · obtain ⟨rfl,rfl⟩ := finishSecond j c y atMainJ last.1 outward
      decide
  · simp only [refinedExtensionAuditPairs,mem_insert,mem_singleton,Prod.mk.injEq]
    rintro (⟨⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl,rfl⟩)
    · exact ⟨by decide,by decide,by decide,⟨6,by decide⟩,⟨1,by decide⟩,
        4,5,12,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,⟨8,by decide⟩,⟨5,by decide⟩,
        6,7,13,by decide,by decide,by decide,by decide,by decide⟩

/-- Separate choices on two compatible groups can be cheaper than
forcing both returns on one original row to use the same side. -/
theorem refinedExtensionAudit_costs :
    groupedExtensionCharge refinedExtensionAuditParents refinedExtensionAuditPieces
        refinedExtensionAuditParent refinedExtensionAuditParent = 4 ∧
    groupedExtensionCharge refinedExtensionAuditParents refinedExtensionAuditPieces
        refinedExtensionAuditParent refinedExtensionAuditGroup = 2 ∧
    (∑ e ∈ extendibleCrossingPairs refinedExtensionAuditParents refinedExtensionAuditPieces refinedExtensionAuditParent,
      min ((refinedExtensionAuditPieces e.1.1).idxOf e.1.2)
        ((refinedExtensionAuditPieces e.2.1).length - ((refinedExtensionAuditPieces e.2.1).idxOf e.2.2 + 1))) = 2 ∧
    (∀ e ∈ extendibleCrossingPairs refinedExtensionAuditParents refinedExtensionAuditPieces refinedExtensionAuditParent,
      refinedExtensionAuditGroup e.1.1 = refinedExtensionAuditGroup e.2.1) := by
  unfold groupedExtensionCharge
  rw [refinedExtensionAudit_pairs]
  refine ⟨by decide,by decide,by decide,?_⟩
  intro e atPair
  simp only [refinedExtensionAuditPairs,mem_insert,mem_singleton] at atPair
  rcases atPair with rfl | rfl <;> rfl

theorem refinedExtensionAuditParents_fullFree (cutoff : ℕ) :
    BridgeFree (Before refinedExtensionAuditParents) cutoff := by
  let lo : Fin 2 → Fin 12 := ![0,4]
  let hi : Fin 2 → Fin 12 := ![7,11]
  let rows : Fin 5 → Option (Fin 2 × Bool) :=
    ![none,some (0,false),some (0,true),some (1,false),some (1,true)]
  exact fullFree_of_private_return_relabel refinedExtensionAuditParents lo hi (by decide)
    rows (by decide) (by decide) (by decide) cutoff

end OnlineReachabilityPreservers.SourceAudit
