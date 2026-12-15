import OnlineReachabilityPreservers.ZinniaArea

/-! Erase the high-load incidences, then use a fractional packing bound only on the remaining corners. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {A B C D : ℕ} {w : Weight n}

def Cold (w : Weight n) (D : ℕ) (t : Corner rows) :=
  Disjoint (Yew.marks t) (heavy rows w D)

def Budget (rows : Fin p → List (Fin n)) (C : ℕ) : Prop :=
  ∃ (w : Weight n) (D A B : ℕ) (P : Corner rows → Prop),
    bill rows w < D*(A+1) ∧ A + 6*B ≤ C ∧ Targets P ∧
    Covered (fun t => P t ∧ Cold w D t) B

theorem cheap (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (price : bill rows w < D*(A+1)) : (heavy rows w D).card ≤ A := by
  by_contra! high
  exact price.not_ge ((Nat.mul_le_mul_left D high).trans (heavy_cost one free w D))

theorem Budget.repair (test : Budget rows C) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) :
    ∃ E : Finset (Place n p), E.card ≤ C ∧ HalfSixIntervalTriangleIncidenceCover rows E := by
  obtain ⟨w,D,U,V,P,price,fit,sel,rest⟩ := test
  obtain ⟨E,size,hit⟩ := rest.erase one (five free)
  refine ⟨heavy rows w D ∪ E, (card_union_le ..).trans
    ((Nat.add_le_add (cheap one free price) size).trans fit),sel.hit ?_⟩
  intro t ht survive
  obtain ⟨left,right⟩ := disjoint_union_right.mp survive
  exact hit t ⟨ht,left⟩ right

theorem area_budget (ss : ∀ i, (rows i).Nodup) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (price : (gaps rows).card < D*(C+1))
    (large : ∀ c : DirectedRowTriangle rows, Needed c →
      ∃ l, D ≤ area (readAt c l)) :
    Budget rows C := by
  let P (t : Corner rows) := D ≤ area t
  refine ⟨fun _ => 1,D,C,0,P,by simpa [bill] using price,by simp,large,
    0,1,Fin.elim0,Fin.elim0,Fin.elim0,?_,by simp⟩
  rintro t ⟨big,off⟩
  have largeLoad := big.trans (rectangle t (ss _) one free (fun _ => 1)
    (fun _ _ => by decide))
  have live : (t.i,t.y) ∈ Yew.marks t := by simp [Yew.marks]
  exact (disjoint_left.mp off live
    (mem_filter.mpr ⟨mem_univ _,largeLoad⟩)).elim

end OnlineReachabilityPreservers.Zinnia
