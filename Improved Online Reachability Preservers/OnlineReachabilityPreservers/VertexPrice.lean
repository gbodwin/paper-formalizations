import OnlineReachabilityPreservers.VertexRepair

/-! Once the initial pruning is shared, price each high-degree vertex
separately. Only one terminal label per continuation is needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour DescendingReturn Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows kept : Fin p → List (Fin n)}

noncomputable def land (rows : Fin p → List (Fin n)) (h : ℕ) (x : Fin n) :=
  (pairs rows rows h).filter fun t => t.2.1 = x

theorem terminals_cap (rows : Fin p → List (Fin n)) (h : ℕ) (x : Fin n) :
    (terminals rows (land rows h x)).card ≤ p := by
  have inside : terminals rows (land rows h x) ⊆ {x} ×ˢ (univ : Finset (Fin p)) := by
    intro e m
    obtain ⟨i,j,y,z,back,_⟩ := (mem_filter.mp m).2
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp back).2,mem_univ _⟩
  simpa using card_le_card inside

noncomputable def screen (rows kept : Fin p → List (Fin n)) (h : ℕ) (x : Fin n) :=
  pieceIncidences kept univ ∩ heavy (land rows h x) 1

def toll (p h D L : ℕ) := (4*h)^2 * p / (D*L*D)

theorem screen_bound (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (rich : ∀ i y, y ∈ kept i → Supply rows h D L i y)
    (pos : 0 < D*L*D) (x : Fin n) :
    (screen rows kept h x).card ≤ toll p h D L := by
  have valid : land rows h x ⊆ pairs rows rows h := filter_subset _ _
  have pay := paid ok large rich valid 1
  rw [one_mul] at pay
  exact (Nat.le_div_iff_mul_le pos).mpr (pay.trans (Nat.mul_le_mul_left _ (terminals_cap ..)))

theorem caught {i x y} (on : y ∈ kept i) (back : Loop rows h i x y) :
    (i,y) ∈ screen rows kept h x := by
  have m : (i,x,y) ∈ land rows h x :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,back.1.2.1,back⟩,rfl⟩
  exact mem_inter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,on⟩,
    mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,m⟩⟩⟩⟩

end OnlineReachabilityPreservers.VertexTrace
