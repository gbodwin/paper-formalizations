import OnlineReachabilityPreservers.LongFifthTrim

/-! Count the five choices by injecting into the original long paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings Slender
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W D L T : ℕ} {src kept : Fin p → List (Fin n)}

theorem tree (base : NarrowBudget.Support src kept (h+5))
    (sub : ∀ i, (kept i).Sublist (src i)) (supply : Ready src kept W h)
    (pos : 0 < L) (x : Fin n) (i : Fin D ↪ Fin p)
    (seed : ∀ r, ∃ f : Fin T ↪ Fin n, ∀ t,
      Within src kept W (i r) x (f t) ∧ Rich kept D L (i r) (f t)) :
    D*T*D*L*D ≤ (eligible src W).card := by
  classical
  choose y hy using seed
  choose j hj using fun r t => (hy r t).2
  choose z hz using fun r t d => (hj r t d).2
  choose a ha using fun r t d l => (hz r t d l).2
  let U := (((Fin D × Fin T) × Fin D) × Fin L) × Fin D
  let last : U → Fin p := fun ⟨⟨⟨⟨r,t⟩,d⟩,l⟩,e⟩ => a r t d l e
  have route (r t d l e) :
      Start src kept W (i r) (j r t d) (a r t d l e) x (y r t) (z r t d l) := by
    obtain ⟨lt,_,f⟩ := ha r t d l e
    obtain ⟨step,eq⟩ := (hy r t).1
    exact ⟨⟨lt,(hj r t d).1,step.2.1,(hz r t d l).1,(f ⟨0,pos⟩).1.1⟩,step,eq⟩
  have hit : ∀ b, last b ∈ eligible src W := by
    rintro ⟨⟨⟨⟨r,t⟩,d⟩,l⟩,e⟩
    exact supply.long sub (route r t d l e).last
  have inj : Function.Injective last := by
    rintro ⟨⟨⟨⟨r,t⟩,d⟩,l⟩,e⟩ ⟨⟨⟨⟨u,v⟩,b⟩,w⟩,c⟩ same
    change a r t d l e = a u v b w c at same
    have right := route u v b w c
    rw [← same] at right
    obtain ⟨iu,yv,jb,zw⟩ := LongFifth.label base sub supply (route r t d l e) right
    obtain rfl := i.injective iu
    obtain rfl := (y r).injective yv
    obtain rfl := (j r t).injective jb
    obtain rfl := (z r t d).injective zw
    rw [(a r t d l).injective same]
  let f (b : U) : ↥(eligible src W) := ⟨last b,hit b⟩
  have one : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  simpa only [U,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f one

end OnlineReachabilityPreservers.LongFifth
