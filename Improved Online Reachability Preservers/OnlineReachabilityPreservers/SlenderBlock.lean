import OnlineReachabilityPreservers.ReturnStartsCaps

/-! A return to an earlier block is needed only at the first position
of a descending chain. The middle step can use the whole middle path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Slender
open Finset Detour OrderedExpansion AllCrossings
open HalfCrossing (block marked mem_marked)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L : ℕ} {src kept : Fin p → List (Fin n)}

def Rich (kept : Fin p → List (Fin n)) (D L : ℕ) :=
  Fan (Before kept) D L (Fan (Before kept) D L (fun _ _ => True))

theorem block_bound (base : NarrowBudget.Support src kept (h+4))
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (pos : 0 < L) (i : Fin p) (S : Finset (Fin n))
    (on : ∀ y ∈ S, y ∈ kept i)
    (eq : ∀ y ∈ S, ∀ u ∈ S, block src W i y = block src W i u)
    (rich : ∀ y ∈ S, Rich kept D L i y) :
    S.card * D * L * D ≤ (eligible src W).card := by
  classical
  choose j hj using fun y : S => rich y y.property
  choose z hz using fun y d => (hj y d).2
  choose a ha using fun y d l => (hz y d l).2
  let T := ((↥S × Fin D) × Fin L) × Fin D
  let last : T → Fin p := fun ⟨⟨⟨y,d⟩,l⟩,e⟩ => a y d l e
  have land (y : S) (d l e) :
      Landing kept i (j y d) (a y d l e) y (z y d l) := by
    obtain ⟨lt,t,f⟩ := ha y d l e
    exact ⟨lt,(hj y d).1,on _ y.property,(hz y d l).1,(f ⟨0,pos⟩).1.1⟩
  have hit : ∀ x, last x ∈ eligible src W := by
    rintro ⟨⟨⟨y,d⟩,l⟩,e⟩
    exact supply.long sub (land y d l e).last
  have inj : Function.Injective last := by
    rintro ⟨⟨⟨y,d⟩,l⟩,e⟩ ⟨⟨⟨u,b⟩,r⟩,c⟩ same
    change a y d l e = a u b r c at same
    have right := land u b r c
    rw [← same] at right
    obtain ⟨yu,jb,zr⟩ := label base sub supply le_rfl (land y d l e) right
      (eq _ u.property _ y.property)
    obtain rfl := Subtype.ext yu
    obtain rfl := (j y).injective jb
    obtain rfl := (z y d).injective zr
    rw [(a y d l).injective same]
  let f (x : T) : ↥(eligible src W) := ⟨last x,hit x⟩
  have one : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  simpa only [T,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f one

end OnlineReachabilityPreservers.Slender
