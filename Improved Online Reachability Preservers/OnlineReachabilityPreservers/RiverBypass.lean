import OnlineReachabilityPreservers.FullEightCapacity
import OnlineReachabilityPreservers.FullSevenForcedTurns

/-! Reverse the river to bypass the repeated row of a seven-step walk. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {P R : I} {s t : V}

theorem bypass (w : OtherRowWalk rows R s t 7) {a : ℕ} (ha : a ≤ 2)
    (off : ∀ j < 7, j < a ∨ a+4 < j → w.row j ≠ P)
    (pr : P ≠ R) {z : V} {B C D : I}
    (ret : EightReturn rows R t z B C D)
    (b : B ≠ P) (c : C ≠ P) (d : D ≠ P) (zs : Before rows R z s) :
    Route rows P (w.vertex (a+5)) (w.vertex a) 6 := by
  have head : Route rows P s (w.vertex a) a :=
    ⟨a,le_rfl,⟨w.vertex,w.row,w.first,rfl,fun j hj =>
      ⟨off j (by omega) (.inl hj),(w.step j (by omega)).2⟩⟩⟩
  obtain ⟨_,_,_,_,u,v,tu,uv,vz⟩ := ret
  have r := pref b.symm (.inr tu) (pref c.symm (.inr uv)
    (pref d.symm (.inr vz) (pref pr (.inr zs) head)))
  have r : Route rows P (w.vertex 7) (w.vertex a) (a+4) := by rw [w.last]; exact r
  interval_cases a
  · exact pref (off 5 (by decide) (by omega)).symm (.inr (w.step 5 (by decide)).2)
      (pref (off 6 (by decide) (by omega)).symm (.inr (w.step 6 (by decide)).2) r)
  · exact pref (off 6 (by decide) (by omega)).symm (.inr (w.step 6 (by decide)).2) r
  exact r

theorem no_bypass (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    {a : ℕ} (ha : a ≤ 2) (eq : w.row a = w.row (a+4)) {z : V} {B C D : I}
    (ret : EightReturn rows R t z B C D)
    (b : B ≠ w.row a) (c : C ≠ w.row a) (d : D ≠ w.row a) (zs : Before rows R z s) : False := by
  have off : ∀ j < 7, j < a ∨ a+4 < j → w.row j ≠ w.row a := by
    intro j hj h e
    rcases h with lt|lt
    · have := triangle_free_repeat_gap (@unique) safe w (fun p => minimal p) lt (by omega) e
      omega
    have := triangle_free_repeat_gap (@unique) safe w (fun p => minimal p) lt hj (eq.symm.trans e.symm)
    omega
  have back := (shortest_otherRowWalk w (fun p => minimal p)).2 a (a+4) (by omega) (by omega) eq
  rw [← eq] at back
  obtain ⟨l,le,⟨v⟩⟩ := bypass w ha off (w.step a (by omega)).1 ret b c d zs
  exact (safe.noWalkSeven (@unique) free (by omega) back).false v

end OnlineReachabilityPreservers.River
