import OnlineReachabilityPreservers.NarrowBudgetKey

/-! With a fixed first row, the two free landing positions and two
free row choices inject into the original p row labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open OrderedExpansion
variable {n p D L k h : ℕ} {rows mid kept : Fin p → List (Fin n)}

theorem tree (base : Support rows kept k) (budget : h+4 ≤ k)
    {s : Fin p} {x : Fin n}
    (seed : Fan (Leg rows mid kept h) D L
      (Fan (Leg rows mid kept h) D L (Fan (Leg rows mid kept h) D L (fun _ _ => True))) s x) :
    (D*L)^2 ≤ p := by
  by_cases hd : D = 0
  · simp [hd]
  by_cases hl : L = 0
  · simp [hl]
  let a : Fin D := ⟨0,by omega⟩
  let f : Fin L := ⟨0,by omega⟩
  obtain ⟨i,first⟩ := seed
  obtain ⟨y,fy⟩ := (first a).2
  choose j second using fun b => (fy b).2
  choose z fz using fun b c => (second b c).2
  choose m third using fun b c d => (fz b c d).2
  choose t ft using fun b c d e => (third b c d e).2
  let finish : (Fin D × Fin L) × (Fin D × Fin L) → Fin p :=
    fun ⟨⟨c,b⟩,e,d⟩ => m b c d e
  have chain (b c d e) : Chain rows mid kept h (i a) (j b c) (m b c d e)
      x (y b) (z b c d) (t b c d e f) :=
    ⟨(second b c).1.ne',(third b c d e).1,(fy b).1,(fz b c d).1,(ft b c d e f).1.step⟩
  have inj : Function.Injective finish := by
    rintro ⟨⟨c,b⟩,e,d⟩ ⟨⟨c',b'⟩,e',d'⟩ same
    change m b c d e = m b' c' d' e' at same
    have right := chain b' c' d' e'
    rw [← same] at right
    obtain ⟨by',cj,dz⟩ := key base budget (chain b c d e) right
      (second b c).1 (second b' c').1
    obtain rfl := y.injective by'
    obtain rfl := (j b).injective cj
    obtain rfl := (z b c).injective dz
    rw [(m b c d).injective same]
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using Fintype.card_le_of_injective finish inj

end OnlineReachabilityPreservers.NarrowBudget
