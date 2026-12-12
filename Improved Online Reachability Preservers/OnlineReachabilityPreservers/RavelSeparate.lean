import OnlineReachabilityPreservers.RavelRank

/-! A single block tag prevents both arc repetitions and nested river repetitions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows : Fin p → List (Fin n)} {J : Type*}
    {pieces : J → List (Fin n)} {parent : J → Fin p}

/-- A piece occupies one early score block. No position on another
piece of the same path can lie in that block or have a charged key. -/
structure Fits (rows : Fin p → List (Fin n)) (L : ℕ) (pieces : J → List (Fin n))
    (parent : J → Fin p) : Prop where
  pos : ∀ ⦃j x⦄, x ∈ pieces j → 0 < early rows (parent j) x
  same : ∀ ⦃j x y⦄, x ∈ pieces j → y ∈ pieces j →
    early rows (parent j) x / L = early rows (parent j) y / L
  away : ∀ ⦃i j x y⦄, i ≠ j → parent i = parent j → x ∈ pieces i → y ∈ pieces j →
    (rows (parent i)).idxOf x / L ≠ early rows (parent i) y / L
  avoid : ∀ ⦃i j x y⦄, i ≠ j → parent i = parent j → x ∈ pieces i → y ∈ pieces j →
    key rows L (parent i) x ∉ lower rows L (parent i) y

theorem Fits.exclude (h : Fits rows L pieces parent)
    {i j : J} {x y u v : Fin n} (ne : i ≠ j) (eq : parent i = parent j)
    (on : x ∈ pieces i) (step : Before rows (parent i) x y)
    (a : u ∈ pieces j) (b : v ∈ pieces j)
    (left : early rows (parent i) u / L ≤ (rows (parent i)).idxOf x / L)
    (right : (rows (parent i)).idxOf y ≤ early rows (parent i) v) : False := by
  have same := h.same a b
  rw [← eq] at same
  exact h.away ne eq on a (le_antisymm
    ((Nat.div_le_div_right (step.2.2.le.trans right)).trans_eq same.symm) left)

theorem Fits.no_arc (h : Fits rows L pieces parent)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    {i j : J} {x y u v z : Fin n} {a c : Fin p} (ne : i ≠ j) (eq : parent i = parent j)
    (xy : Before pieces i x y) (uv : Before pieces j u v)
    (old : Before rows (parent i) x y) (on : v ∈ rows (parent j))
    (ia : parent i ≠ a) (ic : parent i ≠ c)
    (vz : Before rows a v z) (zx : Before rows c z x) (arc : RowArcStart rows (parent i) u y) :
    False := by
  have positive := h.pos uv.1
  rw [← eq] at on positive
  exact h.exclude ne eq xy.1 old uv.2.1 uv.1
    (below old.1 on ia ic vz zx (h.avoid ne eq xy.1 uv.2.1))
    (above free unique safe positive arc)

end OnlineReachabilityPreservers.Ravel
