import OnlineReachabilityPreservers.HalfSixAvoidanceSample
import OnlineReachabilityPreservers.FullSevenConstant
import OnlineReachabilityPreservers.HalfAllLiteralCapacity

/-! The two endpoints of each comparison contribute separate incidences,
even when the original labels or original paths repeat. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type} [DecidableEq V] {paths : I → List V} {d : ℕ}

def corner (b : Bridge (Before paths) d) : Option (Fin (d+1)) × Bool → I × V
  | (none,false) => (b.river,b.vertex 0)
  | (none,true) => (b.river,b.vertex (Fin.last (d+1)))
  | (some i,false) => (b.arc i,b.vertex i.castSucc)
  | (some i,true) => (b.arc i,b.vertex i.succ)

theorem corner_mem (b : Bridge (Before paths) d) (i) :
    (corner b i).2 ∈ paths (corner b i).1 := by
  rcases i with ⟨_|i,_|_⟩
  exacts [b.riverStep.1,b.riverStep.2.1,(b.arcStep i).1,(b.arcStep i).2.1]

theorem corner_injective (b : Bridge (Before paths) d) : Function.Injective (corner b) := by
  have ends := listBefore_ne b.riverStep
  have step (i) := listBefore_ne (b.arcStep i)
  have ne := b.river_ne_arc
  have arcs := b.distinctArcs
  rintro ⟨_|i,_|_⟩ ⟨_|j,_|_⟩ eq <;>
    simp only [corner,Prod.mk.injEq] at eq <;> grind [Function.Injective]

def footprint {α : Type} [DecidableEq α] (b : Bridge (Before paths) d) (π : I × V → α) :=
  univ.image (π ∘ corner b)

theorem footprint_card {α : Type} [DecidableEq α] (b : Bridge (Before paths) d)
    (π : I × V → α) (inj : ∀ i x j y, x ∈ paths i → y ∈ paths j →
      π (i,x) = π (j,y) → (i,x) = (j,y)) :
    (footprint b π).card = 2*(d+2) := by
  have one : Function.Injective (π ∘ corner b) :=
    fun i j h => corner_injective b (inj _ _ _ _ (corner_mem b i) (corner_mem b j) h)
  rw [footprint,card_image_of_injective _ one]
  simp [Fintype.card_option]
  omega

end OnlineReachabilityPreservers.IncidenceSample
