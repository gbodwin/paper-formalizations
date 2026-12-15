import OnlineReachabilityPreservers.ZoneHaloMaximum

/-! The two external tests at cutoff eight. The first records a terminal as well as the paths that witness the score. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

def Rim (rows : Fin p → List (Fin n)) (P : Fin p) (x y : Fin n)
    (l : List (Fin p)) (w : Fin n) :=
  w ≠ x ∧ ∃ (R : Fin p) (t : Fin n) (a b : List (Fin p)),
    l = R :: (a ++ b) ∧ Before rows R t w ∧
    Guarded rows (Last R w) t x a ∧ Last R w P y ∧ Guarded rows (Last R w) y w b ∧
    l.Nodup ∧ P ∉ l ∧ l.length ≤ 3

def Arc (rows : Fin p → List (Fin n)) : Test n p :=
  fun P x y l => Before rows P y x ∧ ∃ w, Rim rows P x y l w

def Early (rows : Fin p → List (Fin n)) : Test n p :=
  fun P x y l => Before rows P y x ∧ Guarded rows (Last P y) x y l ∧
    l.Nodup ∧ P ∉ l ∧ l.length ≤ 4

def Protected (rows kept : Fin p → List (Fin n)) : Prop :=
  ∀ ⦃i x y l⦄, x ∈ kept i → Arc rows i x y l →
    ∃ z b w, (rows i).idxOf y ≤ (rows i).idxOf z ∧ Before rows i z x ∧
      Rim rows i x z b w ∧ (∀ j ∈ b, kept j = []) ∧ ∀ j, w ∉ kept j

structure Core (rows kept : Fin p → List (Fin n)) : Prop extends Base rows where
  full : HalfBridgeFree (Before rows) 8
  sub : ∀ i, (kept i).Sublist (rows i)
  arc : Protected rows kept
  early : Saved rows kept (Early rows)

theorem Core.lift (h : Core rows kept) (step : Before kept P x y) :
    Before rows P x y := listBefore_of_sublist (h.simple P) (h.sub P) step

theorem Core.ban {l : List (Fin p)} (h : Core rows kept) (d : Before rows R x t)
    (r : Guarded rows (Last R t) x t l) (nd : l.Nodup) (off : R ∉ l)
    (size : l.length ≤ 7) : False := by
  obtain ⟨q,short,b,id,last⟩ := r.bridge nd off d (show l.length+1 ≤ 8 by omega)
  exact h.full short b (by rw [id]; exact last rfl)

end OnlineReachabilityPreservers.EightRanks
