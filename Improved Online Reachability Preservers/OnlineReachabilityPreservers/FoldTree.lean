import OnlineReachabilityPreservers.CrossingCount
import OnlineReachabilityPreservers.CascadeVolume

/-! Apply the three-step bound to every selected return at once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Finset
open Cascade (Fan)
open OnlineReachabilityPreservers.Span MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p D L k r W : ℕ} {rows kept : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}

theorem tree (h : Crossing.Core kept rows k) (budget : 2*r+6 ≤ k) (hp : 0 < p)
    {x : Fin n}
    (seed : Fan (Crossing.Leg kept rows T r) D L
      (Fan (Crossing.Leg kept rows T r) D L (Fan (Crossing.Leg kept rows T r) D L (fun _ => True))) x) :
    (D*L)^3 ≤ n := by
  obtain ⟨i,first⟩ := seed ⟨0,hp⟩
  choose y fy using fun a => (first a).2
  choose j second using fun a b => (fy a b).2 (i a)
  choose z fz using fun a b c => (second a b c).2
  choose m third using fun a b c d => (fz a b c d).2 (j a b c)
  choose t ft using fun a b c d e => (third a b c d e).2
  let finish : (Fin D × Fin L) × (Fin D × Fin L) × (Fin D × Fin L) → Fin n :=
    fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ => t a b c d e f
  have chain (a b c d e f) : Crossing.Chain kept rows T r (i a) (j a b c) (m a b c d e)
      x (y a b) (z a b c d) (t a b c d e f) :=
    ⟨(second a b c).1,(third a b c d e).1,(fy a b).1,(fz a b c d).1,(ft a b c d e f).1⟩
  have inj : Function.Injective finish := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ ⟨⟨a',b'⟩,⟨c',d'⟩,e',f'⟩ same
    change t a b c d e f = t a' b' c' d' e' f' at same
    have right := chain a' b' c' d' e' f'
    rw [← same] at right
    obtain ⟨ai,by',cj,dz,em⟩ := (chain a b c d e f).unique h budget right
    obtain rfl := i.injective ai
    obtain rfl := (y a).injective by'
    obtain rfl := (j a b).injective cj
    obtain rfl := (z a b c).injective dz
    obtain rfl := (m a b c d).injective em
    rw [(t a b c d e).injective same]
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,one_mul,mul_assoc] using
    Fintype.card_le_of_injective finish inj

end OnlineReachabilityPreservers.Fold
