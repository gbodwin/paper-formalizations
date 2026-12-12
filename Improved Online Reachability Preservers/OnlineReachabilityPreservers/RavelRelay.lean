import OnlineReachabilityPreservers.RavelVia
import OnlineReachabilityPreservers.RavelCompress

/-! A test on the original paths. Group the destinations of two successive
returns, the second early, provided the first has a later early alternative. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

def Target (rows : Fin p → List (Fin n)) (i : Fin p) (x t : Fin n) : Prop :=
  ∃ v y w, RowArcStart rows i x v ∧ (v = y ∨ Before rows i v y) ∧
    Return rows i x y ∧ Before rows i y w ∧ RowEarlyStart rows i x w ∧ RowEarlyStart rows i y t

noncomputable def relay (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n) :=
  ((rows i).toFinset.filter (Target rows i x)).image fun t => (rows i).idxOf t / L

noncomputable def budget (rows : Fin p → List (Fin n)) (L : ℕ) :=
  ∑ a ∈ pieceIncidences rows univ, (relay rows L a.1 a.2).card

theorem target_iff_via {t} : Target rows i x t ↔ ∃ y, Via rows i x y t := by
  constructor
  · rintro ⟨v,y,w,h⟩
    exact ⟨y,v,w,h⟩
  rintro ⟨y,v,w,h⟩
  exact ⟨v,y,w,h⟩

theorem mem_relay_of_via {y t} (h : Via rows i x y t) :
    (rows i).idxOf t/L ∈ relay rows L i x := by
  refine mem_image.mpr ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,target_iff_via.mpr ⟨y,h⟩⟩,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,last⟩ := h; exact last.1.1

theorem witness (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hx : x ∈ rest kept L i) {k} (hit : k ∈ lower kept L i x) (nz : k.val ≠ 0) :
    ∃ t ∈ kept i, (kept i).idxOf t/L = k.val ∧ (rows i).idxOf t/L ∈ relay rows L i x := by
  obtain ⟨y,t,_,ht,eq,via⟩ := via_of_key ss sub free unique safe hx hit nz
  exact ⟨t,ht,eq,mem_relay_of_via via⟩

end OnlineReachabilityPreservers.Ravel
