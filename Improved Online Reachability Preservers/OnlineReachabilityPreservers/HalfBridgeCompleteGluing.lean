import Mathlib.Data.Fintype.Perm
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.HalfBridgeReversalGraphs
import OnlineReachabilityPreservers.HighGirthSupportTemplate
import OnlineReachabilityPreservers.ReducedWordIncidenceGirth

/-! Two-class reversal repair can lose arbitrarily close to a quarter of the mass. -/

namespace OnlineReachabilityPreservers
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

private abbrev CompleteReversalGroup (t : ℕ) := RowReversalGroup (⊤ : SimpleGraph (Fin t))

private theorem completeReversalGroup_card (t : ℕ) :
    Fintype.card (CompleteReversalGroup t) = t.choose 2 := by
  let ordered : CompleteReversalGroup t ≃ {p : Fin t × Fin t // p.1 < p.2} :=
    { toFun := fun e => ⟨ofLex e.val,e.property.1⟩
      invFun := fun p => ⟨toLex p.val,p.property,by simpa using p.property.ne⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr ordered,Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_product_filter_lt (α := Fin t))

private theorem two_mul_choose_two (m : ℕ) :
    (2*m).choose 2 = m*(2*m-1) := by
  rw [Nat.choose_two_right,show (2*m)*(2*m-1)=2*(m*(2*m-1)) by ring]
  simp

private theorem completeReversalGroup_cross_card {m : ℕ} (classes : Fin (2*m) → Bool) :
    ((univ : Finset (CompleteReversalGroup (2*m))).filter
      (fun e => classes (ofLex e.val).1 ≠ classes (ofLex e.val).2)).card ≤ m^2 := by
  let E := CompleteReversalGroup (2*m)
  let side (b : Bool) := (univ : Finset (Fin (2*m))).filter fun r => classes r = b
  let cross : Finset E := univ.filter fun e => classes (ofLex e.val).1 ≠ classes (ofLex e.val).2
  let orient (e : E) := if classes (ofLex e.val).1 = false then ofLex e.val else Prod.swap (ofLex e.val)
  have image : cross.image orient ⊆ side false ×ˢ side true := by
    intro p on
    obtain ⟨e,he,rfl⟩ := mem_image.mp on
    have unequal := (mem_filter.mp he).2
    cases left : classes (ofLex e.val).1 <;> cases right : classes (ofLex e.val).2 <;>
      simp [orient,side,left,right] at unequal ⊢
  have injective : Function.Injective orient := by
    let undo (p : Fin (2*m) × Fin (2*m)) := toLex (min p.1 p.2,max p.1 p.2)
    have recovers (e : E) : undo (orient e) = e.val := by
      have h := e.property.1.le
      unfold orient undo
      split
      · rw [min_eq_left h,max_eq_right h]
        rfl
      · change toLex (min (ofLex e.val).2 (ofLex e.val).1,
          max (ofLex e.val).2 (ofLex e.val).1) = e.val
        rw [min_eq_right h,max_eq_left h]
        rfl
    intro e f same
    apply Subtype.ext
    exact (recovers e).symm.trans ((congrArg undo same).trans (recovers f))
  have counts : (side false).card+(side true).card = 2*m := by
    have partition : Disjoint (side false) (side true) := by
      apply disjoint_left.mpr
      intro i one two
      exact Bool.false_ne_true ((mem_filter.mp one).2.symm.trans (mem_filter.mp two).2)
    rw [← card_union_of_disjoint partition,show side false ∪ side true = univ by
      ext i
      cases h : classes i <;> simp [side,h]]
    simp
  have prod : (side false).card*(side true).card ≤ m^2 := by
    let l := (side false).card
    let r := (side true).card
    have inequality : 4*(l*r) ≤ (l+r)^2 := by
      exact_mod_cast (show 4*((l:ℝ)*r) ≤ ((l:ℝ)+r)^2 by
        nlinarith only [sq_nonneg ((l:ℝ)-r)])
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ ≤ (l+r)^2 := inequality
      _ = 4*m^2 := by rw [show l+r=2*m from counts]; ring
  calc
    _ = (cross.image orient).card := (card_image_of_injective _ injective).symm
    _ ≤ (side false ×ˢ side true).card := card_le_card image
    _ = (side false).card*(side true).card := card_product _ _
    _ ≤ m^2 := prod

private theorem completeReversalGroup_same_card {m : ℕ} (classes : Fin (2*m) → Bool) :
    m*(m-1) ≤ ((univ : Finset (CompleteReversalGroup (2*m))).filter
      (fun e => classes (ofLex e.val).1 = classes (ofLex e.val).2)).card := by
  let E := CompleteReversalGroup (2*m)
  let same (e : E) := classes (ofLex e.val).1 = classes (ofLex e.val).2
  let cross := (univ : Finset E).filter fun e => ¬ same e
  let mono := (univ : Finset E).filter same
  have size : mono.card+cross.card = m*(2*m-1) := by
    have partition : Disjoint mono cross := by
      apply disjoint_left.mpr
      intro e equal different
      exact (mem_filter.mp different).2 (mem_filter.mp equal).2
    rw [← card_union_of_disjoint partition,show mono ∪ cross = univ by
      ext e
      by_cases h : same e <;> simp [mono,cross,h]]
    rw [card_univ,completeReversalGroup_card,two_mul_choose_two]
  have crossBound : cross.card ≤ m^2 := completeReversalGroup_cross_card classes
  have combined : m*(2*m-1) = m*(m-1)+m^2 := by
    rw [show 2*m-1 = (m-1)+m by omega,mul_add,pow_two]
  change m*(m-1) ≤ mono.card
  rw [combined] at size
  omega

private theorem completeReversalGroup_loss {m w : ℕ} (wide : 2 ≤ w)
    (kept : Fin (2*m) → List (RowReversalVertex ⊤ w)) (classes : Fin (2*m) → Bool)
    (sub : ∀ i, (kept i).Sublist (rowReversalPaths ⊤ w i))
    (separated : ∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j) :
    (∑ i, (kept i).length)+m*(m-1)*(w-1) ≤ ∑ i : Fin (2*m), (rowReversalPaths ⊤ w i).length := by
  have upper := rowReversalPaths_two_class_sum_loss (G := (⊤ : SimpleGraph (Fin (2*m)))) (one_le_two.trans wide)
    sub classes (fun {_ _ _ _} => separated)
  let mono := (univ : Finset (CompleteReversalGroup (2*m))).filter
    (fun e => classes (ofLex e.val).1 = classes (ofLex e.val).2)
  have fee : (∑ e : CompleteReversalGroup (2*m),
      if classes (ofLex e.val).1 = classes (ofLex e.val).2 then w-1 else 0) = mono.card*(w-1) := by
    rw [← sum_filter]
    simp [mono]
  have feeLower := Nat.mul_le_mul_right (w-1) (completeReversalGroup_same_card classes)
  change (∑ i, (kept i).length) +
    (∑ e : CompleteReversalGroup (2*m),
        if classes (ofLex e.val).1 = classes (ofLex e.val).2 then w-1 else 0) ≤ _ at upper
  rw [fee] at upper
  exact (Nat.add_le_add_left feeLower _).trans upper

/-- At any finite half cutoff and prescribed density, glue complete
reversal blocks. Every assignment of two row classes leaves at least
`m*(m-1)` monochromatic blocks per support. Each such block costs at
least `w-1` deleted incidences. -/
theorem exists_dense_halfFree_complete_reversal_repair_loss (cutoff density : ℕ) {m w : ℕ}
    (many : 2 ≤ m) (wide : 2 ≤ w) (dense : density < w) :
    ∃ n : ℕ, 0 < n ∧
      ∃ paths : Fin (n*(2*m)) → List (Fin n),
        Function.Injective paths ∧
        (∀ i, (paths i).Nodup ∧ 2 ≤ (paths i).length) ∧ HalfBridgeFree (Before paths) cutoff ∧
        (∑ i, (paths i).length) = n*(2*(m*(2*m-1)*w)) ∧
        density*max n (n*(2*m)) < ∑ i, (paths i).length ∧
        ∀ (kept : Fin (n*(2*m)) → List (Fin n)) (classes : Fin (n*(2*m)) → Bool),
          (∀ i, (kept i).Sublist (paths i)) →
          (∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j) →
          (∑ i, (kept i).length)+n*(m*(m-1)*(w-1)) ≤ ∑ i, (paths i).length := by
  classical
  let G : SimpleGraph (Fin (2*m)) := ⊤
  let U := RowReversalVertex G w
  let template := rowReversalPaths G w
  let width := m*(2*m-1)*w
  let radius := 2*max 2 cutoff
  let P := ReducedWordGroup width radius
  let _ : Fintype (ReducedWordBall width radius) := Fintype.ofFinite _
  let _ : Fintype P := inferInstanceAs (Fintype (Equiv.Perm (ReducedWordBall width radius)))
  let n := Fintype.card P
  have nPos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have radiusPos : 0 < radius := by dsimp [radius]; omega
  have sizes : Fintype.card U = width := by
    rw [Fintype.card_congr (ofLex : U ≃ RowReversalGroup G × Fin w),Fintype.card_prod,
      show Fintype.card (RowReversalGroup G) = (2*m).choose 2 from completeReversalGroup_card _,
      two_mul_choose_two,Fintype.card_fin]
  have templateMass : (∑ i, (template i).length) = 2*width := by
    rw [rowReversalPaths_total_length,Nat.card_eq_fintype_card,sizes]
  let names := Fintype.equivFin P
  let points := Fintype.equivFinOfCardEq sizes
  let supports (g : Fin n) : List (Fin n) :=
    (reducedWordSupport (names.symm g)).map names
  let incIso : (pathIncidenceGraph supports) ≃g
      (pathIncidenceGraph (reducedWordSupport (size := width) (limit := radius))) :=
    { toEquiv := Equiv.sumCongr names.symm names.symm
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [pathIncidenceGraph,supports,List.mem_map]
        all_goals
          constructor
          · intro on
            exact ⟨_,on,names.apply_symm_apply _⟩
          · rintro ⟨x,on,eq⟩
            exact (show x = _ by
              simpa only [Equiv.symm_apply_apply] using congrArg names.symm eq) ▸ on }
  have girth : ((2*max 2 cutoff : ℕ):ℕ∞) < (pathIncidenceGraph supports).egirth := by
    rw [incIso.egirth_eq]
    exact reducedWordSupport_egirth _ _
  let embed (g : Fin n) : U ↪ Fin n :=
    points.toEmbedding.trans ((reducedWordSupportEmbedding radiusPos (names.symm g)).trans
      names.toEmbedding)
  have covered (g : Fin n) (x : U) : embed g x ∈ supports g :=
    List.mem_map.mpr ⟨_,reducedWordSupportEmbedding_mem radiusPos (names.symm g) (points x),rfl⟩
  have supportPos : 0 < width := by
    have : 0 < 2*m-1 := by omega
    dsimp [width]
    positivity
  let _ : Nonempty U := Fintype.card_pos_iff.mp (by rw [sizes]; exact supportPos)
  let paths := supportTemplateRows template embed
  have maximum : HalfBridgeFree (Before paths) (max 2 cutoff) :=
    supportTemplateRows_halfFree template embed supports (rowReversalPaths_simple G w)
      (rowReversalPaths_halfFree G w _) covered girth
  have simple (i : Fin (n*(2*m))) : (paths i).Nodup :=
    (rowReversalPaths_simple G w _).map (embed _).injective
  have localLong (i : Fin (2*m)) : 2 ≤ (template i).length := by
    let x : Fin (2*m) := ⟨0,by omega⟩
    let y : Fin (2*m) := ⟨1,by omega⟩
    have apart : x ≠ y := by intro h; have eq := congrArg Fin.val h; simp [x,y] at eq
    have other : ∃ j, i ≠ j := by
      by_cases eq : i=x
      · exact ⟨y,eq ▸ apart⟩
      · exact ⟨x,eq⟩
    obtain ⟨j,ne⟩ := other
    have edge : G.Adj i j := by simpa [G] using ne
    obtain ⟨a,b,step,_⟩ := (rowReversalPaths_reverse_iff G wide i j).mpr edge
    change Before template i a b at step
    by_contra! short
    have positive := List.length_pos_of_mem step.1
    obtain ⟨vertex,one⟩ := List.length_eq_one_iff.mp
      (show (template i).length = 1 by omega)
    exact listBefore_ne step ((List.mem_singleton.mp (one ▸ step.1)).trans
      (List.mem_singleton.mp (one ▸ step.2.1)).symm)
  have long (i : Fin (n*(2*m))) : 2 ≤ (paths i).length := by
    dsimp [paths,supportTemplateRows]
    rw [List.length_map]
    exact localLong _
  have mass : (∑ i, (paths i).length) = n*(2*width) := by
    rw [supportTemplateRows_total_length,templateMass]
  have larger : n ≤ n*(2*m) := Nat.le_mul_of_pos_right n (by omega)
  have densityBound : density*max n (n*(2*m)) < n*(2*width) := by
    rw [max_eq_right larger,show density*(n*(2*m)) = n*((2*m)*density) by ring]
    apply Nat.mul_lt_mul_of_pos_left _ nPos
    calc
      _ < (2*m)*w := Nat.mul_lt_mul_of_pos_left dense (by omega)
      _ ≤ 2*width := by
        dsimp [width]
        rw [show 2*(m*(2*m-1)*w) = ((2*m)*w)*(2*m-1) by ring]
        exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨n,nPos,paths,nontrivial_halfFree_paths_injective simple long (le_max_left _ _) maximum,
    fun i => ⟨simple i,long i⟩,fun {_} short => maximum (short.trans (le_max_right _ _)),
    mass,mass ▸ densityBound,?_⟩
  intro kept classes sub separated
  exact supportTemplateRows_two_class_loss template embed (m*(m-1)*(w-1))
    (rowReversalPaths_simple G w) (fun localRows labels localSub sep =>
      completeReversalGroup_loss wide localRows labels localSub (fun {_ _ _ _} => sep))
    kept classes sub (fun {_ _ _ _} => separated)

/-- The retained fraction in a two-class repair can be forced as low as
three quarters plus `1/(4*m)`, at any prescribed finite half cutoff and
at arbitrarily high density in both budgets. -/
theorem exists_dense_halfFree_two_class_retention_near_three_quarters
    (cutoff density m : ℕ) (many : 2 ≤ m) :
    ∃ n : ℕ, 0 < n ∧
      ∃ paths : Fin (n*(2*m)) → List (Fin n),
        Function.Injective paths ∧
        (∀ i, (paths i).Nodup ∧ 2 ≤ (paths i).length) ∧ HalfBridgeFree (Before paths) cutoff ∧
        density*max n (n*(2*m)) < ∑ i, (paths i).length ∧
        ∀ (kept : Fin (n*(2*m)) → List (Fin n)) (classes : Fin (n*(2*m)) → Bool),
          (∀ i, (kept i).Sublist (paths i)) →
          (∀ {i j x y}, i ≠ j → Before kept i x y → Before kept j y x → classes i ≠ classes j) →
          (4*m)*(∑ i, (kept i).length) ≤ (3*m+1)*(∑ i, (paths i).length) := by
  let w := max (2*m) (density+1)
  have room : 2*m ≤ w := le_max_left _ _
  have wide : 2 ≤ w := (by omega : 2 ≤ 2*m).trans room
  have enough : density < w := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  obtain ⟨n,nPos,paths,distinct,simple,free,mass,dense,loss⟩ :=
    exists_dense_halfFree_complete_reversal_repair_loss cutoff density many wide enough
  refine ⟨n,nPos,paths,distinct,simple,free,dense,?_⟩
  intro kept classes sub separated
  let M := ∑ i, (paths i).length
  let K := ∑ i, (kept i).length
  let L := n*(m*(m-1)*(w-1))
  have bound : K+L ≤ M := loss kept classes sub (fun {_ _ _ _} => separated)
  have one : (2*m-1)*w+w = (2*m)*w := calc
    _ = (2*m-1+1)*w := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
  have two : (2*m)*(w-1)+2*m = (2*m)*w := calc
    _ = (2*m)*(w-1+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]
  have order : (2*m-1)*w ≤ (2*m)*(w-1) := by omega
  have covered : (m-1)*M ≤ (4*m)*L := calc
    _ = (2*n*m*(m-1))*((2*m-1)*w) := by rw [show M = _ from mass]; ring
    _ ≤ (2*n*m*(m-1))*((2*m)*(w-1)) := Nat.mul_le_mul_left _ order
    _ = _ := by dsimp [L]; ring
  have keptBound : (4*m)*K+(4*m)*L ≤ (4*m)*M := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ bound
  have equal : (4*m)*M = (3*m+1)*M+(m-1)*M := by
    rw [← Nat.add_mul,show 3*m+1+(m-1) = 4*m by omega]
  rw [equal] at keptBound
  show (4*m)*K ≤ (3*m+1)*M
  omega

end OnlineReachabilityPreservers
