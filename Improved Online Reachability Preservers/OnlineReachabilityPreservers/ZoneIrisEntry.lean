import OnlineReachabilityPreservers.ZoneIrisRim

/-! A protected early landing cannot follow the start of a short entrance on the direct path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

theorem Core.earlyBound (h : Core rows kept) (start : x ∈ kept P) (on : y ∈ rows P)
    {a : List (Fin p)} (entry : Route kept y x a)
    (nd : a.Nodup) (off : P ∉ a) (len : a.length ≤ 3)
    (clear : ∀ z, Before rows P z x → Guarded rows (Last P z) y x a) :
    score rows (Early rows) P x ≤ (rows P).idxOf y := by
  refine h.early.bound (fun _ _ _ _ e => e.1) start on ?_
  rintro z b ⟨zx,tail,one,outside,short⟩ dead yz
  apply h.ban yz ((clear z zx).append tail)
  · refine List.nodup_append.mpr ⟨nd,one,?_⟩
    rintro i m j hit rfl
    obtain ⟨u,hu⟩ := entry.active m
    exact apart dead hu hit
  · simp [off,outside]
  rw [List.length_append]
  omega

theorem Core.returning (h : Core rows kept) (on : x ∈ rows P) (back : y ∈ rows P)
    (ne : x ≠ y) {a : List (Fin p)} (tail : Guarded rows (Last P y) x y a)
    (nd : a.Nodup) (off : P ∉ a) (len : a.length ≤ 4) :
    (rows P).idxOf y ≤ score rows (Early rows) P x := by
  rcases listBefore_total (paths := rows) on back ne with f|r
  · exact (h.ban f tail nd off (by omega)).elim
  exact score_ge (l := a) back ⟨r,tail,nd,off,len⟩

end OnlineReachabilityPreservers.EightRanks
