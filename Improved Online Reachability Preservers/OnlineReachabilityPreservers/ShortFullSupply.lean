import OnlineReachabilityPreservers.ShortFullEntry

/-! Five long continuations at the source suffice at every cutoff.
At a successor choose a row with a unique intersection first, then
charge at most one successor to each excluded label. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open Detour.Fork

theorem supply (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 3) (on : y ∈ rows i) (cross : Cross rows W i y h)
    (wide : 5 ≤ (wideRows rows (L+(h+1)) y).card) :
    ∃ j B, ∃ f : Fin L ↪ Fin n, ∃ c : Fin L → Fin p,
      ∀ l, Entry rows W h i j (c l) y (f l) B := by
  obtain ⟨S,one,turns⟩ := turn cross
  obtain ⟨g,good⟩ := choose_rows (D := 1) (h := 1) free on _ wide
    (fun _ m => List.mem_of_mem_take (mem_filter.mp m).2) S one
  let j := g 0
  obtain ⟨m,out,left⟩ := good 0
  have take : y ∈ (rows j).take ((rows j).length - (L+(h+1))) := (mem_filter.mp m).2
  have hit := List.mem_of_mem_take take
  obtain ⟨x,t,a,back⟩ := turns j out hit
  have lt := (List.mem_take_iff_idxOf_lt hit).mp take
  obtain ⟨f,e⟩ := interval_embedding (S := L+(h+1)) (rows j) (ss _)
    (a := (rows j).idxOf y + 1) (by omega)
  have next (k) : Before rows j y (f k) := ⟨hit,(e k).1,by rw [(e k).2];omega⟩
  have pick (k) : ∃ c, f k ∈ rows c ∧ Single rows j c (f k) := by
    have atZ := (e k).1
    obtain ⟨r,s⟩ := choose_rows (D := 1) (h := 0) free atZ (incident rows (f k))
      (by have := rich atZ;omega) (fun _ h => (mem_filter.mp h).2) ∅ (by simp)
    exact ⟨r 0,(mem_filter.mp (s 0).1).2,(s 0).2.2⟩
  choose c property using pick
  have limit : (insert i a.toFinset).card ≤ h+1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans back.length))
  have inj : Function.Injective c := by
    intro k l eq
    have onL := (property k).1
    rw [eq] at onL
    exact f.injective ((property l).2.2 (e k).1 onL)
  obtain ⟨q,clear⟩ := Summit.avoid _ limit (fun r k => c k = r)
    (fun _ _ _ _ a b => inj (a.trans b.symm))
  revert clear q
  rw [Nat.add_sub_cancel]
  intro q clear
  refine ⟨j,a.toFinset,q.trans f,c ∘ q,?_⟩
  intro k
  have fresh : c (q k) ∉ insert i a.toFinset := fun m => clear k _ m rfl
  obtain ⟨ne,off⟩ := not_or.mp (mt mem_insert.mpr fresh)
  exact ⟨on,next _,(property _).1,left,(property _).2,ne,
    (List.toFinset_card_le _).trans back.length,off,_,_,_,back,rfl⟩

end OnlineReachabilityPreservers.ShortFull
