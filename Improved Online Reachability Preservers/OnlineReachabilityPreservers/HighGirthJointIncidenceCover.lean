import OnlineReachabilityPreservers.HalfSixJointIncidenceCover
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Lift an incidence deletion mask along supports of large girth. -/
namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- If the incidences of each row lie in its designated support, a directed
triangle has all three rows in one support whenever the support girth exceeds six. -/
theorem DirectedRowTriangle.owners_eq_of_egirth {I J V : Type*} [DecidableEq V]
    {paths : I → List V} {supports : J → List V} (cycle : DirectedRowTriangle paths)
    (owner : I → J) (on : ∀ {i x}, x∈paths i → x∈supports (owner i))
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∀ i, owner (cycle.row i)=owner (cycle.row 2) := by
  let x := cycle.vertex 0
  let y := cycle.vertex 1
  let z := cycle.vertex 2
  have xy : Before paths (cycle.row 0) x y := cycle.step 0
  have yz : Before paths (cycle.row 1) y z := cycle.step 1
  have zx : Before paths (cycle.row 2) z x := cycle.step 2
  let pieces : Fin 3 → List V := ![[x,y],[y,z],[x,z]]
  have first : Before pieces 0 x y := by
    simp [SourceAudit.BeforeIn,pieces,listBefore_ne xy,(listBefore_ne xy).symm]
  have second : Before pieces 1 y z := by
    simp [SourceAudit.BeforeIn,pieces,listBefore_ne yz,(listBefore_ne yz).symm]
  have river : Before pieces 2 x z := by
    simp [SourceAudit.BeforeIn,pieces,listBefore_ne zx,(listBefore_ne zx).symm]
  have cover {i v} (present : v∈pieces i) : v∈supports (owner (cycle.row i)) := by
    fin_cases i
    · simp [pieces] at present
      rcases present with rfl | rfl
      · exact on xy.1
      · exact on xy.2.1
    · simp [pieces] at present
      rcases present with rfl | rfl
      · exact on yz.1
      · exact on yz.2.1
    · simp [pieces] at present
      rcases present with rfl | rfl
      · exact on zx.2.1
      · exact on zx.1
  let bridge := threeListBridge (by decide : (0:Fin 3)≠1) (by decide : (2:Fin 3)≠0)
    (by decide : (2:Fin 3)≠1) first second river
  have fixed := bridge.owners_eq_river_of_egirth (owner ∘ cycle.row) (fun {_ _} => cover)
    (cutoff := 3) (by decide) girth
  intro i
  fin_cases i
  · exact fixed 0
  · exact fixed 1
  · rfl

/-- An embedding of a triangle-free template on each support introduces no
directed triangle on distinct rows when the support girth exceeds six. -/
theorem supportTemplateRows_no_directed_triangle {n t : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] [Nonempty U]
    (template : Fin t → List U) (embed : Fin n → U ↪ V) (supports : Fin n → List V)
    (simple : ∀ i, (template i).Nodup) (absent : IsEmpty (DirectedRowTriangle template))
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    IsEmpty (DirectedRowTriangle (supportTemplateRows template embed)) := by
  let label : Fin (n*t) ≃ Fin n × Fin t := finProdFinEquiv.symm
  let owner (i : Fin (n*t)) := (label i).1
  let slot (i : Fin (n*t)) := (label i).2
  refine ⟨fun cycle => ?_⟩
  have on {i v} (present : v∈supportTemplateRows template embed i) : v∈supports (owner i) := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp present
    exact covered _ _
  have assigned := cycle.owners_eq_of_egirth owner (fun {_ _} => on) girth
  let g := owner (cycle.row 2)
  let project := Function.invFun (embed g)
  have left (v : U) : project (embed g v)=v := Function.leftInverse_invFun (embed g).injective v
  have projectRow (i : Fin 3) :
      (supportTemplateRows template embed (cycle.row i)).map project=template (slot (cycle.row i)) := by
    change ((template (slot (cycle.row i))).map (embed (owner (cycle.row i)))).map project=_
    rw [show owner (cycle.row i)=g from assigned i,List.map_map,
      show project ∘ embed g=id from funext left,List.map_id_fun,id_eq]
  exact absent.false
    { row := slot ∘ cycle.row
      vertex := project ∘ cycle.vertex
      distinctRows := by
        intro i j equal
        exact cycle.distinctRows (label.injective (Prod.ext ((assigned i).trans (assigned j).symm) equal))
      step := fun i => by
        have pathSimple : ((supportTemplateRows template embed (cycle.row i)).map project).Nodup := by
          rw [projectRow]
          exact simple _
        have ordered := listBefore_map project pathSimple (cycle.step i)
        simpa only [SourceAudit.BeforeIn,projectRow,Function.comp_apply] using ordered }

/-- Place the same incidence mask on the copy of a template in each support. -/
noncomputable def supportTemplateMask {n t u m : ℕ}
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) :
    Finset (Fin (n*t) × Fin m) := by
  classical
  exact univ.filter fun a =>
    ∃ x, ((finProdFinEquiv.symm a.1).2,x)∈deleted ∧
      embed (finProdFinEquiv.symm a.1).1 x=a.2

/-- Erasing the lifted mask gives precisely the lifted erased template. -/
theorem erasePieceIncidences_supportTemplateRows {n t u m : ℕ} (template : Fin t → List (Fin u))
    (deleted : Finset (Fin t × Fin u)) (embed : Fin n → Fin u ↪ Fin m) :
    erasePieceIncidences (supportTemplateRows template embed) (supportTemplateMask deleted embed)=
      supportTemplateRows (erasePieceIncidences template deleted) embed := by
  classical
  funext i
  let label : Fin n × Fin t := finProdFinEquiv.symm i
  change ((template label.2).map (embed label.1)).filter _ =
    ((template label.2).filter _).map (embed label.1)
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  apply not_congr
  simp [supportTemplateMask,label]

/-- A joint cover of a simple template hits every rectangle after lifting
the mask along supports of girth greater than four. -/
theorem supportTemplateMask_hits_rectangles {n t u m : ℕ}
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : (4:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    ∀ edge ∈ commonVertexPairRectangles (supportTemplateRows template embed),
      (edge∩supportTemplateMask deleted embed).Nonempty := by
  classical
  let paths := supportTemplateRows template embed
  let mask := supportTemplateMask deleted embed
  let localKept := erasePieceIncidences template deleted
  let label : Fin (n*t) ≃ Fin n × Fin t := finProdFinEquiv.symm
  have localUnique := (halfSixJointIncidenceCover_erased_properties template simple deleted cover).1
  have unique {i j x y} (different : i≠j) (xi : x∈erasePieceIncidences paths mask i)
      (xj : x∈erasePieceIncidences paths mask j) (yi : y∈erasePieceIncidences paths mask i)
      (yj : y∈erasePieceIncidences paths mask j) : x=y := by
    have keptEq : erasePieceIncidences paths mask = supportTemplateRows localKept embed :=
      erasePieceIncidences_supportTemplateRows template deleted embed
    rw [keptEq] at xi xj yi yj
    obtain ⟨a,ai,ax⟩ := List.mem_map.mp xi
    obtain ⟨b,bj,bx⟩ := List.mem_map.mp xj
    obtain ⟨c,ci,cy⟩ := List.mem_map.mp yi
    obtain ⟨d,dj,dy⟩ := List.mem_map.mp yj
    change embed (label i).1 a=x at ax
    change embed (label j).1 b=x at bx
    change embed (label i).1 c=y at cy
    change embed (label j).1 d=y at dy
    by_cases owners : (label i).1=(label j).1
    · rw [← owners] at bx dy
      have ab := (embed (label i).1).injective (ax.trans bx.symm)
      have cd := (embed (label i).1).injective (cy.trans dy.symm)
      have slots : (label i).2≠(label j).2 := fun same => different (label.injective (Prod.ext owners same))
      have ac : a=c := @localUnique (label i).2 (label j).2 a c slots ai (ab.symm ▸ bj) ci (cd.symm ▸ dj)
      exact ax.symm.trans ((congrArg (embed (label i).1) ac).trans cy)
    · exact pathIncidenceGraph_unique_intersections_of_egirth girth
        owners (ax ▸ covered _ _) (bx ▸ covered _ _) (cy ▸ covered _ _) (dy ▸ covered _ _)
  intro edge on
  obtain ⟨pair,paired,placement⟩ := mem_biUnion.mp on
  obtain ⟨points,pointsOn,rfl⟩ := mem_image.mp placement
  obtain ⟨subset,twoCount⟩ := mem_powersetCard.mp pointsOn
  obtain ⟨x,y,apart,rfl⟩ := card_eq_two.mp twoCount
  have ordered := (mem_filter.mp paired).2
  have xOn := mem_inter.mp (subset (mem_insert_self _ _))
  have yOn := mem_inter.mp (subset (mem_insert_of_mem (mem_singleton_self _)))
  by_contra absentHit
  have keep {i v} (onRow : i∈({pair.1,pair.2}:Finset (Fin (n*t))))
      (onVertex : v∈({x,y}:Finset (Fin m))) (onPath : v∈paths i) :
      v∈erasePieceIncidences paths mask i := by
    refine mem_erasePieceIncidences.mpr ⟨onPath,fun gone => absentHit ?_⟩
    exact ⟨(i,v),mem_inter.mpr ⟨mem_product.mpr ⟨onRow,onVertex⟩,gone⟩⟩
  have first : pair.1∈({pair.1,pair.2}:Finset (Fin (n*t))) := mem_insert_self _ _
  have second : pair.2∈({pair.1,pair.2}:Finset (Fin (n*t))) := mem_insert_of_mem (mem_singleton_self _)
  have xIn : x∈({x,y}:Finset (Fin m)) := mem_insert_self _ _
  have yIn : y∈({x,y}:Finset (Fin m)) := mem_insert_of_mem (mem_singleton_self _)
  exact apart (unique ordered.ne
    (keep first xIn (List.mem_toFinset.mp xOn.1)) (keep second xIn (List.mem_toFinset.mp xOn.2))
    (keep first yIn (List.mem_toFinset.mp yOn.1)) (keep second yIn (List.mem_toFinset.mp yOn.2)))

/-- Purely local rectangles stay in one support, and absence of a local
row triangle rules out all interval-triangle constraints after gluing. -/
theorem halfSixJointIncidenceCover_supportTemplateRows {n t u m : ℕ} [Nonempty (Fin u)]
    (template : Fin t → List (Fin u)) (deleted : Finset (Fin t × Fin u))
    (embed : Fin n → Fin u ↪ Fin m) (supports : Fin n → List (Fin m))
    (simple : ∀ i, (template i).Nodup) (cover : HalfSixJointIncidenceCover template deleted)
    (absent : IsEmpty (DirectedRowTriangle template)) (covered : ∀ g x, embed g x∈supports g)
    (girth : (6:ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfSixJointIncidenceCover (supportTemplateRows template embed) (supportTemplateMask deleted embed) := by
  have absentGlobal := supportTemplateRows_no_directed_triangle template embed supports simple absent covered girth
  refine ⟨supportTemplateMask_hits_rectangles template deleted embed supports simple cover covered
    (lt_trans (by norm_num : (4:ℕ∞)<6) girth),⟨?_,?_⟩⟩
  · intro v pattern _
    exact (absentGlobal.false (DirectedRowTriangle.ofTerminalPattern pattern)).elim
  · intro b cycle j _
    exact (absentGlobal.false cycle).elim

end OnlineReachabilityPreservers
