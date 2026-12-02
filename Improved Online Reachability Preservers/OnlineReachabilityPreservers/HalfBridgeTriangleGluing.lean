import OnlineReachabilityPreservers.HalfBridgeTriangleBlocks
import OnlineReachabilityPreservers.IncidenceGirthCleaning
import OnlineReachabilityPreservers.LocalSourceCounting

/-! Place the triangle construction in many high-girth incidence supports. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {S V : Type*} [LinearOrder S] [LinearOrder V]

/-- Relabel the three rows of each triangle within its own support. -/
noncomputable def triangleBlockGluedRows {copies : ℕ} (embed : S → TriangleBlockVertex copies ↪ V)
    (r : S ×ₗ Fin 3) : List V :=
  (triangleBlockRows copies (ofLex r).2).map (embed (ofLex r).1)

private theorem triangleBlock_mapped_before {copies : ℕ} (f : TriangleBlockVertex copies ↪ V)
    {i : Fin 3} {x y : TriangleBlockVertex copies} :
    Before (fun j => (triangleBlockRows copies j).map f) i (f x) (f y) ↔
      Before (triangleBlockRows copies) i x y := by
  have simple : ((triangleBlockRows copies i).map f).Nodup :=
    (triangleBlockRows_simple copies i).map f.injective
  constructor
  · intro step
    obtain ⟨a,seenA,equalA⟩ := List.mem_map.mp step.1
    obtain ⟨b,seenB,equalB⟩ := List.mem_map.mp step.2.1
    have xOn : x∈triangleBlockRows copies i := f.injective equalA ▸ seenA
    have yOn : y∈triangleBlockRows copies i := f.injective equalB ▸ seenB
    have apart : x≠y := fun h => listBefore_ne step (congrArg f h)
    rcases listBefore_total xOn yOn apart with before | after
    · exact before
    · exact (step.2.2.not_gt (listBefore_map f simple after).2.2).elim
  · exact listBefore_map f simple

/-- Local half exclusion survives the incidence gluing when the supports have sufficiently large girth. -/
theorem triangleBlockGluedRows_halfFree {copies cutoff : ℕ} (supports : S → List V)
    (embed : S → TriangleBlockVertex copies ↪ V)
    (covered : ∀ g x, embed g x∈supports g)
    (girth : ((2*cutoff : ℕ) : ℕ∞)<(pathIncidenceGraph supports).egirth) :
    HalfBridgeFree (Before (triangleBlockGluedRows embed)) cutoff := by
  intro d short bridge earlier
  let owner (r : S ×ₗ Fin 3) := (ofLex r).1
  let small (r : S ×ₗ Fin 3) := (ofLex r).2
  let g := owner bridge.river
  have on {i x} (belongs : x∈triangleBlockGluedRows embed i) : x∈supports (owner i) := by
    obtain ⟨v,_,equal⟩ := List.mem_map.mp belongs
    exact equal ▸ covered (owner i) v
  have allAt := bridge.owners_eq_river_of_egirth owner (fun {_ _} => on) short girth
  have inRange {r x} (owned : owner r=g) (present : x∈triangleBlockGluedRows embed r) :
      ∃ v, embed g v=x := by
    obtain ⟨v,_,equals⟩ := List.mem_map.mp present
    change embed (owner r) v=x at equals
    exact ⟨v,owned ▸ equals⟩
  have allVertices (i : Fin (d+2)) : ∃ v, embed g v=bridge.vertex i := by
    cases i using Fin.lastCases with
    | last => exact inRange rfl bridge.riverStep.2.1
    | cast j => exact inRange (allAt j) (bridge.arcStep j).1
  let vertex (i : Fin (d+2)) := Classical.choose (allVertices i)
  have placed (i : Fin (d+2)) : embed g (vertex i)=bridge.vertex i := Classical.choose_spec (allVertices i)
  have recover {r : S ×ₗ Fin 3} (owned : owner r=g) {x y : Fin (d+2)}
      (step : Before (triangleBlockGluedRows embed) r (bridge.vertex x) (bridge.vertex y)) :
      Before (triangleBlockRows copies) (small r) (vertex x) (vertex y) := by
    rw [← placed x,← placed y] at step
    apply (triangleBlock_mapped_before (embed g)).mp
    dsimp only [SourceAudit.BeforeIn,triangleBlockGluedRows,small,owner] at *
    simpa only [owned] using step
  have sameRow {r s : S ×ₗ Fin 3} (left : owner r=g) (right : owner s=g) (eq : small r=small s) :
      r=s := (ofLex : (S ×ₗ Fin 3) ≃ S × Fin 3).injective (Prod.ext (left.trans right.symm) eq)
  let localBridge : Bridge (Before (triangleBlockRows copies)) d :=
    { vertex
      arc := small ∘ bridge.arc
      river := small bridge.river
      distinctVertices := fun i j eq => bridge.distinctVertices ((placed i).symm.trans
        ((congrArg (embed g) eq).trans (placed j)))
      distinctArcs := fun i j eq => bridge.distinctArcs (sameRow (allAt i) (allAt j) eq)
      river_ne_arc := fun i eq => bridge.river_ne_arc i (sameRow rfl (allAt i) eq)
      riverStep := recover rfl bridge.riverStep
      arcStep := fun i => recover (allAt i) (bridge.arcStep i) }
  have order : toLex (owner (bridge.arc (Fin.last d)),small (bridge.arc (Fin.last d)))<
      toLex (owner bridge.river,small bridge.river) := earlier
  rw [allAt (Fin.last d)] at order
  rcases Prod.Lex.toLex_lt_toLex.mp order with different | ⟨_,smaller⟩
  · exact different.false
  · exact triangleBlockRows_halfFree copies cutoff short localBridge smaller

section Loss

variable [Fintype S]

omit [LinearOrder S] in
private theorem triangleGlued_sum (f : S ×ₗ Fin 3 → ℕ) :
    (∑ r, f r)=∑ g : S, ∑ i : Fin 3, f (toLex (g,i)) := by
  calc
    _ = ∑ p : S × Fin 3, f (toLex p) :=
      Fintype.sum_equiv (ofLex : (S ×ₗ Fin 3) ≃ S × Fin 3) _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

omit [LinearOrder S] [LinearOrder V] in
/-- The total mass is the sum of the triangle gadget masses. -/
theorem triangleBlockGluedRows_mass {copies : ℕ} (embed : S → TriangleBlockVertex copies ↪ V) :
    (∑ row, (triangleBlockGluedRows embed row).length)=Fintype.card S*(6*copies) := by
  rw [triangleGlued_sum]
  simp [triangleBlockGluedRows,triangleBlockRows_total_length]

omit [LinearOrder S] in
/-- Each support pays the local loss in any two-class repair. -/
theorem triangleBlockGluedRows_two_class_loss {copies : ℕ} (embed : S → TriangleBlockVertex copies ↪ V)
    (kept : S ×ₗ Fin 3 → List V) (sub : ∀ i, (kept i).Sublist (triangleBlockGluedRows embed i))
    (classes : S ×ₗ Fin 3 → Bool)
    (separate : ∀ {i j x y}, i≠j → Before kept i x y → Before kept j y x → classes i≠classes j) :
    (∑ row, (kept row).length)+Fintype.card S*copies≤Fintype.card S*(6*copies+1) := by
  classical
  have perSupport (g : S) : (∑ i, (kept (toLex (g,i))).length)+copies≤6*copies+1 := by
    let mark (i : Fin 3) := toLex (g,i)
    let keptLocal (i : Fin 3) := (triangleBlockRows copies i).filter fun x => decide (embed g x∈kept (mark i))
    have subLocal (i) : (keptLocal i).Sublist (triangleBlockRows copies i) := List.filter_sublist
    have localSimple (i) : (keptLocal i).Nodup := (subLocal i).nodup (triangleBlockRows_simple copies i)
    have originalSimple (i) : (triangleBlockGluedRows embed (mark i)).Nodup :=
      (triangleBlockRows_simple copies i).map (embed g).injective
    have keptSimple (i) : (kept (mark i)).Nodup := (sub (mark i)).nodup (originalSimple i)
    have seen {i x} (on : x∈keptLocal i) : embed g x∈kept (mark i) :=
      of_decide_eq_true (List.mem_filter.mp on).2
    have counts (i) : (keptLocal i).length=(kept (mark i)).length := by
      let mapped := (keptLocal i).map (embed g)
      have mappedSimple : mapped.Nodup := (localSimple i).map (embed g).injective
      have sets : mapped.toFinset=(kept (mark i)).toFinset := by
        ext v
        simp only [List.mem_toFinset,mapped,List.mem_map]
        constructor
        · rintro ⟨x,present,rfl⟩
          exact seen present
        · intro present
          obtain ⟨x,original,equal⟩ := List.mem_map.mp ((sub (mark i)).subset present)
          exact ⟨x,List.mem_filter.mpr ⟨original,decide_eq_true (equal.symm ▸ present)⟩,equal⟩
      calc
        _ = mapped.length := (List.length_map _).symm
        _ = mapped.toFinset.card := (List.toFinset_card_of_nodup mappedSimple).symm
        _ = _ := sets ▸ (List.toFinset_card_of_nodup (keptSimple i))
    have lift {i x y} (step : Before keptLocal i x y) :
        Before kept (mark i) (embed g x) (embed g y) := by
      have old := listBefore_of_sublist (triangleBlockRows_simple copies i) (subLocal i) step
      have mapped := listBefore_map (embed g) (originalSimple i) old
      exact (listBefore_sublist_iff (originalSimple i) (sub (mark i)) (seen step.1) (seen step.2.1)).mpr mapped
    have result := triangleBlockRows_two_class_loss copies keptLocal subLocal (classes ∘ mark)
      (fun {_ _ _ _} apart forward backward => separate
        (fun same => apart (congrArg (fun r => (ofLex r).2) same)) (lift forward) (lift backward))
    simpa only [counts,mark] using result
  have sums (mass : ℕ) : (∑ _ : S, mass)=Fintype.card S*mass := by simp
  rw [triangleGlued_sum,← sums copies,← sum_add_distrib,← sums (6*copies+1)]
  exact sum_le_sum fun g _ => perSupport g

omit [LinearOrder S] in
/-- With at least eight copies per block, a two-class repair keeps less than six sevenths of the mass. -/
theorem triangleBlockGluedRows_no_six_sevenths_repair [Nonempty S] {copies : ℕ}
    (large : 8≤copies) (embed : S → TriangleBlockVertex copies ↪ V)
    (kept : S ×ₗ Fin 3 → List V) (sub : ∀ i, (kept i).Sublist (triangleBlockGluedRows embed i))
    (classes : S ×ₗ Fin 3 → Bool)
    (separate : ∀ {i j x y}, i≠j → Before kept i x y → Before kept j y x → classes i≠classes j) :
    7*(∑ row, (kept row).length)<6*(∑ row, (triangleBlockGluedRows embed row).length) := by
  rw [triangleBlockGluedRows_mass]
  have count : 0<Fintype.card S := Fintype.card_pos
  have largeMass := Nat.mul_le_mul_left (Fintype.card S) large
  have loss := triangleBlockGluedRows_two_class_loss embed kept sub classes (fun {_ _ _ _} => separate)
  nlinarith only [count,largeMass,loss]

end Loss

end OnlineReachabilityPreservers
