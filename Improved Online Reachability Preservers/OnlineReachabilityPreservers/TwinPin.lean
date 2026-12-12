import OnlineReachabilityPreservers.TwinMask

/-! A row determined by a record's key can be switched on after comparing keys. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset Ledger
variable {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T]

theorem pin (A B : T → Finset I) (key : T → R) (label : R → I) {h : ℕ} (pos : 0 < h)
    (small : ∀ t, ((A t).erase (label (key t))).card ≤ 2)
    (few : ∀ t, (B t).card ≤ h) (off : ∀ t, Disjoint (A t) (B t))
    (marked : ∀ t, label (key t) ∈ A t)
    (unique : ∀ f t u, See f (A t) (B t) → See f (A u) (B u) → key t = key u → t = u) :
    Fintype.card T ≤ 23*h^2 * Fintype.card R := by
  let a (t) := (A t).erase (label (key t))
  let paint (f : I → Fin 2) (r : R) (i : I) := if i = label r then (1 : Fin 2) else f i
  have see f t (m : See f (a t) (B t)) : See (paint f (key t)) (A t) (B t) := by
    constructor
    · intro i hit
      by_cases e : i = label (key t)
      · simp [paint,e]
      simpa [paint,e] using m.1 _ (mem_erase.mpr ⟨e,hit⟩)
    intro i hit
    have ne : i ≠ label (key t) := fun e => disjoint_left.mp (off t) (marked t) (e ▸ hit)
    simpa [paint,ne] using m.2 _ hit
  refine pairs a B key pos small few (fun t => (off t).mono_left (erase_subset ..)) ?_
  intro f t u l r same
  have q := see f u r
  rw [← same] at q
  exact unique _ _ _ (see f t l) q same

omit [Fintype I] in
theorem three {i j c : I} : (({i,j,c} : Finset I).erase c).card ≤ 2 := by
  have sub : ({i,j,c} : Finset I).erase c ⊆ {i,j} := by
    intro k m
    simp only [mem_erase,mem_insert,mem_singleton] at *
    tauto
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

end OnlineReachabilityPreservers.Detour.Twin
