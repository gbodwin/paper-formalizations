import OnlineReachabilityPreservers.ZoneIrisRim

/-! Project a competing route onto its parent paths. A return with two intermediate steps admits a shortcut. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}
structure Trace (rows kept : Fin p → List (Fin n)) extends Core rows kept where
  l : ℕ
  short : l ≤ 7
  v : ℕ → Fin n
  r : ℕ → Fin p
  R : Fin p
  inj : ∀ ⦃i j⦄, i ≤ l → j ≤ l → v i = v j → i = j
  step : ∀ i, i < l → Before kept (r i) (v i) (v (i+1))
  direct : Before kept R (v 0) (v l)
  last : ∀ i, i+1 = l → r i < R
  adj : ∀ i, i+1 < l → r i ≠ r (i+1)
  first : r 0 ≠ R
  barArc : ∀ i j, i < j → j < l → r i = r j →
    score rows (Arc rows) (r i) (v (i+1)) ≤ (rows (r i)).idxOf (v j) →
    (rows (r i)).idxOf (v j) ≤ score rows (Arc rows) (r i) (v i) → False
  barEarly : ∀ i, i < l → r i = R →
    score rows (Early rows) R (v i) ≤ (rows R).idxOf (v l) →
    (rows R).idxOf (v l) ≤ score rows (Early rows) R (v (i+1)) → False

namespace Trace
variable (c : Trace rows kept)

theorem old (i : ℕ) (hi : i < c.l) : Before rows (c.r i) (c.v i) (c.v (i+1)) :=
  c.lift (c.step i hi)

theorem river : Before rows c.R (c.v 0) (c.v c.l) := c.lift c.direct

theorem skip (i : ℕ) (hi : i+2 < c.l) : c.r i ≠ c.r (i+2) := by
  intro eq
  have last := (c.old (i+2) hi).1
  rw [← eq] at last
  exact c.notOn (c.adj i (by omega)).symm (c.old (i+1) (by omega))
    (c.old i (by omega)).2.1 last

theorem margin (i : ℕ) (hi : i < c.l) (same : c.r i = c.R) :
    2 ≤ i ∧ i+3 ≤ c.l := by
  have edge := c.old i hi
  rw [same] at edge
  constructor
  · by_contra! small
    interval_cases i
    · exact c.first same
    exact c.notOn c.first (c.old 0 (by omega)) c.river.1 edge.1
  by_contra! small
  have gap : i+2 = c.l := by
    by_contra ne
    exact (c.last i (by omega)).ne same
  have f := c.old (i+1) (by omega)
  rw [gap] at f
  exact c.notOn (c.last (i+1) gap).ne f edge.2.1 c.river.2.1

theorem back (i : ℕ) (same : c.r i = c.R) (endAt : i+3 = c.l) : False := by
  have a := c.old i (by omega)
  rw [same] at a
  have b := c.old (i+2) (by omega)
  rw [endAt] at b
  have off : c.R ≠ c.r (i+1) := by rw [← same]; exact c.adj i (by omega)
  have lt := c.last (i+2) endAt
  exact c.toBase.two a.2.1 c.river.2.1 (fun e => by
    have := c.inj (show i+1 ≤ c.l by omega) le_rfl e; omega)
    (c.old (i+1) (by omega)) b off lt.ne' (c.adj _ (by omega)) lt

theorem localRise (i : ℕ) (hi : i+3 < c.l) (eq : c.r i = c.r (i+3)) :
    Before rows (c.r i) (c.v i) (c.v (i+3+1)) := by
  have f := c.old i (by omega)
  have l := c.old (i+3) hi
  rw [← eq] at l
  have diff : c.v (i+1) ≠ c.v (i+3) := fun e => by
    have := c.inj (show i+1 ≤ c.l by omega) hi.le e
    omega
  rcases listBefore_total (paths := rows) f.2.1 l.1 diff with rise|drop
  · exact ⟨f.1,l.2.1,f.2.2.trans (rise.2.2.trans l.2.2)⟩
  exact (c.triangle drop (c.old (i+1) (by omega)) (c.old (i+2) (by omega))
    (c.adj _ (by omega)) (c.skip _ (by omega)) (c.adj _ (by omega))).elim

end Trace

end OnlineReachabilityPreservers.EightRanks
