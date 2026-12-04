import Mathlib.Combinatorics.SimpleGraph.Dart
import OnlineReachabilityPreservers.DegreeTwoComponentModel
import OnlineReachabilityPreservers.FiniteCoordinateAveraging

/-! Phase budgets and reciprocal charges for repairing seven-cycles. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
open scoped Classical

/-- A sum of scores depending on a single coordinate is that coordinate's
local score sum, repeated by the common size of its fibers. -/
theorem sum_coordinate_score_mul {C : Type*} [Fintype C]
    {A : C → Type*} [∀ c, Fintype (A c)] (c : C) (score : A c → ℕ) :
    (∑ f : (∀ j, A j), score (f c)) * Fintype.card (A c) =
      Fintype.card (∀ j, A j) * (∑ a, score a) := by
  classical
  let bucket (a : A c) := (univ : Finset (∀ j, A j)).filter fun f => f c = a
  have uniform (a : A c) : (bucket a).card * Fintype.card (A c) = Fintype.card (∀ j, A j) := by
    simpa [bucket] using card_coordinate_filter_mul (A := A) univ c
      (fun _ _ _ => mem_univ _) ({a} : Finset (A c))
  have count : (∑ f : (∀ j, A j), score (f c)) = ∑ a : A c, (bucket a).card * score a := by
    calc
      _ = ∑ a : A c, ∑ f ∈ bucket a, score (f c) := by
        symm
        exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)
          (fun (f : ∀ j, A j) => score (f c))
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        calc
          _ = ∑ f ∈ bucket a, score a := by
            exact sum_congr rfl (fun f hf => congrArg score (mem_filter.mp hf).2)
          _ = _ := by simp
  rw [count, sum_mul, mul_sum]
  exact sum_congr rfl (fun a _ => by
    rw [Nat.mul_right_comm,uniform])

/-- If a soft seven-cycle can delete its sole pivot only when the
other component retains the reciprocal edge, it retains at least
three fifths of its size in the finite product average. -/
theorem soft_seven_cycle_repair_budget {C V : Type*} [Fintype C] [DecidableEq V]
    {A : C → Type*} [∀ c, Fintype (A c)] [∀ c, Nonempty (A c)]
    (c : C) (other : A c → C) (distinct : ∀ a, other a ≠ c)
    (good : ∀ a, Finset (A (other a)))
    (bounded : ∀ a, 7*(good a).card ≤ 3*Fintype.card (A (other a)))
    (mask : A c → Finset V) (pivot : A c → V) (five : ∀ a, (mask a).card = 5)
    (inside : ∀ a, pivot a ∈ mask a) :
    (3*Fintype.card (∀ j, A j))*7 ≤
      5*(∑ f : ∀ j, A j,
        (if f (other (f c)) ∈ good (f c) then (mask (f c)).erase (pivot (f c))
          else mask (f c)).card) := by
  let Ω := (∀ j, A j)
  let N := Fintype.card Ω
  let bad (f : Ω) := f (other (f c)) ∈ good (f c)
  let kept (f : Ω) := if bad f then (mask (f c)).erase (pivot (f c)) else mask (f c)
  have bound : 7*((univ : Finset Ω).filter bad).card ≤ 3*N :=
    independent_chosen_coordinate_bound c other distinct good bounded
  have score (f : Ω) : (kept f).card + (if bad f then 1 else 0) = 5 := by
    by_cases yes : bad f
    · simp [kept,yes,card_erase_of_mem (inside _),five]
    · simp [kept,yes,five]
  have total := sum_congr (s₁ := (univ : Finset Ω)) rfl (fun f _ => score f)
  have indicator : (∑ f : Ω, if bad f then (1 : ℕ) else 0) = ((univ : Finset Ω).filter bad).card := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,indicator,sum_const,card_univ,nsmul_eq_mul] at total
  change (3*N)*7 ≤ 5*(∑ f, (kept f).card)
  change (∑ f : Ω, (kept f).card) + ((univ : Finset Ω).filter bad).card = N*5 at total
  omega

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private noncomputable def chargeComponentVertices (c : G.ConnectedComponent) : Finset V :=
  univ.filter fun v => v ∈ c.supp

private theorem dart_in_two_vertex_component {c : G.ConnectedComponent}
    (size : (chargeComponentVertices c).card = 2) {d e : G.Dart}
    (dComp : G.connectedComponentMk d.fst = c) (eComp : G.connectedComponentMk e.fst = c) :
    d = e ∨ d = e.symm := by
  have sndComp (f : G.Dart) (h : G.connectedComponentMk f.fst = c) :
      G.connectedComponentMk f.snd = c := by
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj f.adj, h]
  have endpoints (f : G.Dart) (h : G.connectedComponentMk f.fst = c) :
      ({f.fst, f.snd} : Finset V) = chargeComponentVertices c := by
    apply eq_of_subset_of_card_le
    · intro v on
      have left : f.fst ∈ chargeComponentVertices c := by simp [chargeComponentVertices,h]
      have right : f.snd ∈ chargeComponentVertices c := by simp [chargeComponentVertices,sndComp f h]
      rcases mem_insert.mp on with rfl | other
      · exact left
      · exact (mem_singleton.mp other).symm ▸ right
    · simp [size,f.fst_ne_snd]
  have sameEnds := (endpoints d dComp).trans (endpoints e eComp).symm
  have left : d.fst = e.fst ∨ d.fst = e.snd := by
    have on : d.fst ∈ ({e.fst,e.snd} : Finset V) := sameEnds ▸ mem_insert_self _ _
    simpa using on
  have right : d.snd = e.fst ∨ d.snd = e.snd := by
    have on : d.snd ∈ ({e.fst,e.snd} : Finset V) := sameEnds ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using on
  rcases left with ll | lr <;> rcases right with rl | rr
  · exact (d.fst_ne_snd (ll.trans rl.symm)).elim
  · exact Or.inl (Dart.ext _ _ (Prod.ext ll rr))
  · exact Or.inr (Dart.ext _ _ (Prod.ext lr rl))
  · exact (d.fst_ne_snd (lr.trans rr.symm)).elim

/-- Choosing a dart from each charged component with reciprocal dart in
a two-vertex component gives distinct targets. Each two-vertex target
only has one unoriented edge, and reversal stays in the source component. -/
theorem reciprocal_component_charge_card_le (mate : G.Dart → G.Dart)
    (involution : Function.Involutive mate) (reverses : ∀ d, mate d.symm = (mate d).symm)
    (charged : Finset G.ConnectedComponent) (chooseDart : ∀ c ∈ charged, G.Dart)
    (source : ∀ c h, G.connectedComponentMk (chooseDart c h).fst = c)
    (two : ∀ c h,
      ((univ : Finset V).filter fun v =>
        v ∈ (G.connectedComponentMk (mate (chooseDart c h)).fst).supp).card = 2) :
    charged.card ≤ ((univ : Finset G.ConnectedComponent).filter
      fun c => ((univ : Finset V).filter fun v => v ∈ c.supp).card = 2).card := by
  classical
  let targets := (univ : Finset G.ConnectedComponent).filter fun c => (chargeComponentVertices c).card = 2
  let target (c : ↥charged) := G.connectedComponentMk (mate (chooseDart c.val c.property)).fst
  have injective : Function.Injective target := by
    intro a b same
    let da := chooseDart a.val a.property
    let db := chooseDart b.val b.property
    have possibilities := dart_in_two_vertex_component
      (c := target b) (two b.val b.property) (d := mate da) (e := mate db) same rfl
    apply Subtype.ext
    rcases possibilities with direct | reverse
    · have eq := involution.injective direct
      exact (source a.val a.property).symm.trans
        ((congrArg (fun d : G.Dart => G.connectedComponentMk d.fst) eq).trans (source b.val b.property))
    · rw [← reverses] at reverse
      have eq := involution.injective reverse
      exact (source a.val a.property).symm.trans
        ((congrArg (fun d : G.Dart => G.connectedComponentMk d.fst) eq).trans
          ((ConnectedComponent.connectedComponentMk_eq_of_adj db.adj.symm).trans (source b.val b.property)))
  have imageSize : (charged.attach.image target).card = charged.card := by
    rw [card_image_of_injective _ injective,card_attach]
  have contained : charged.attach.image target ⊆ targets := by
    intro c on
    obtain ⟨d,_,rfl⟩ := mem_image.mp on
    exact mem_filter.mpr ⟨mem_univ _,two d.val d.property⟩
  rw [← imageSize]
  exact card_le_card contained


/-- The retained endpoints which still have a retained neighbor. -/
noncomputable def occupiedMaskEndpoints (G : SimpleGraph V) (mask : Finset V) : Finset V :=
  mask.filter fun x => ∃ y ∈ mask, G.Adj x y

omit [Fintype V] in
/-- Distinct charged components can only charge disjoint selected edges
of a fixed degree-one mask. Both endpoints of each charge therefore
occupy distinct slots among mask vertices that keep a neighbor. -/
theorem two_mul_reciprocal_charges_le_occupied_endpoints
    (mate : G.Dart → G.Dart) (involution : Function.Involutive mate)
    (reverses : ∀ d, mate d.symm = (mate d).symm)
    (charged : Finset G.ConnectedComponent) (dart : ↥charged → G.Dart)
    (source : ∀ a, G.connectedComponentMk (dart a).fst = a.val)
    (target : G.ConnectedComponent) (mask : Finset V) (safe : HasAtMostOneNeighbor G.Adj mask)
    (occupies : ∀ a : ↥charged, G.connectedComponentMk (mate (dart a)).fst = target →
      (mate (dart a)).fst ∈ mask ∧ (mate (dart a)).snd ∈ mask) :
    2*(charged.attach.filter
      (fun a => G.connectedComponentMk (mate (dart a)).fst = target)).card ≤
        (occupiedMaskEndpoints G mask).card := by
  let hits := charged.attach.filter fun a => G.connectedComponentMk (mate (dart a)).fst = target
  let sourceDart (a : ↥hits) (front : Bool) := if front then dart a.val else (dart a.val).symm
  let targetDart (a : ↥hits) (front : Bool) := mate (sourceDart a front)
  have endpoints (a : ↥hits) (front : Bool) :
      (targetDart a front).fst ∈ mask ∧ (targetDart a front).snd ∈ mask := by
    have both := occupies a.val (mem_filter.mp a.property).2
    cases front
    · change (mate (dart a.val).symm).fst ∈ mask ∧ (mate (dart a.val).symm).snd ∈ mask
      rw [reverses]
      exact both.symm
    · simpa only [targetDart,sourceDart,ite_true] using both
  have sameSource (a : ↥hits) (front : Bool) :
      G.connectedComponentMk (sourceDart a front).fst = a.val.val := by
    cases front
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (dart a.val).adj.symm).trans
        (source a.val)
    · exact source a.val
  let inject (a : ↥hits × Bool) : ↥(occupiedMaskEndpoints G mask) :=
    ⟨(targetDart a.1 a.2).fst, mem_filter.mpr
      ⟨(endpoints a.1 a.2).1, (targetDart a.1 a.2).snd, (endpoints a.1 a.2).2, (targetDart a.1 a.2).adj⟩⟩
  have unique : Function.Injective inject := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have centers : (targetDart a b).fst = (targetDart c d).fst := congrArg Subtype.val eq
    have leaves := safe (endpoints a b).1 (endpoints a b).2 (endpoints c d).2
      (Or.inl (targetDart a b).adj) (Or.inl (centers.symm ▸ (targetDart c d).adj))
    have sameDart : targetDart a b = targetDart c d := Dart.ext _ _ (Prod.ext centers leaves)
    have sameSourceDart := involution.injective sameDart
    have ac : a = c := by
      apply Subtype.ext
      apply Subtype.ext
      exact (sameSource a b).symm.trans ((congrArg (fun e : G.Dart => G.connectedComponentMk e.fst)
        sameSourceDart).trans (sameSource c d))
    subst c
    suffices bd : b = d by rw [bd]
    cases b <;> cases d
    · rfl
    · exact ((dart a.val).symm_ne sameSourceDart).elim
    · exact ((dart a.val).symm_ne sameSourceDart.symm).elim
    · rfl
  have bound := Fintype.card_le_of_injective inject unique
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.mul_comm] using bound

omit [Fintype V] in
/-- A bound counting every vertex of the fixed mask as a slot. -/
theorem two_mul_reciprocal_charges_le_selected_card
    (mate : G.Dart → G.Dart) (involution : Function.Involutive mate)
    (reverses : ∀ d, mate d.symm = (mate d).symm)
    (charged : Finset G.ConnectedComponent) (dart : ↥charged → G.Dart)
    (source : ∀ a, G.connectedComponentMk (dart a).fst = a.val)
    (target : G.ConnectedComponent) (mask : Finset V) (safe : HasAtMostOneNeighbor G.Adj mask)
    (occupies : ∀ a : ↥charged, G.connectedComponentMk (mate (dart a)).fst = target →
      (mate (dart a)).fst ∈ mask ∧ (mate (dart a)).snd ∈ mask) :
    2*(charged.attach.filter
      (fun a => G.connectedComponentMk (mate (dart a)).fst = target)).card ≤ mask.card :=
  (two_mul_reciprocal_charges_le_occupied_endpoints mate involution reverses
    charged dart source target mask safe occupies).trans
      (card_le_card (filter_subset _ _))

/-- Retaining at least two thirds of a fixed component leaves enough
credit for one unit per selected matching edge charged to it. -/
theorem fixed_component_credit_le (size retained credit : ℕ)
    (density : 2*size ≤ 3*retained) (charge : 2*credit ≤ retained) :
    3*size+credit ≤ 5*retained := by omega

/-- An occupied endpoint can pay for half a charge. -/
theorem fixed_component_credit_of_occupied_endpoints (size retained occupied credit : ℕ)
    (balance : 6*size+occupied ≤ 10*retained) (charge : 2*credit ≤ occupied) :
    3*size+credit ≤ 5*retained := by omega

end OnlineReachabilityPreservers
