import OnlineReachabilityPreservers.TerminalCutInterval

/-! Transport an entrance through a second visit to the terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Detour Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p K t t' : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}
variable {i z R S : Fin p} {v y u : V} {b : List (Fin p)}

/-- A chain which enters the terminal for the first time cannot do so on
a path earlier than its direct path. The chain need not be vertex-simple. -/
theorem arrival (free : HalfBridgeFree (Before rows) K)
    (fit : t+2 ≤ K) (possible : Possible rows t v i S) : S ≤ i := by
  obtain ⟨a,len,nd,x,w,river,front,last⟩ := possible
  let G (j : Fin p) (w : V) := w = v → j = i
  have start : Guarded rows G x w a := front.mono (fun _ _ _ e => e)
    (fun _ _ ne eq => (ne eq).elim)
  have finish : Guarded rows G w v [i] := .cons ⟨last,fun _ => rfl⟩ (.nil _)
  have clean : (S :: (a ++ [i])).Nodup := List.nodup_append_comm.mp
    (show ([i] ++ S :: a).Nodup from nd)
  obtain ⟨d,le,B,id,eq⟩ := (start.append finish).bridge (List.nodup_cons.mp clean).2
    (List.nodup_cons.mp clean).1 river (by rw [List.length_append]; simp; omega : (a ++ [i]).length+1 ≤ K)
  exact le_of_not_gt fun lt => free le B (by rw [id,eq rfl]; exact lt)

/-- Splice a reserved entrance on z directly into its departure. This
saves a comparison and skips the intermediate occurrence of v. -/
theorem splice (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (cut : Reserved rows kept t) (first : Before kept z v y)
    (middle : Guarded kept (fun _ w => w ≠ v) y u b)
    (last : Before kept i u v) (nd : (i :: z :: b).Nodup)
    (short : t + 1 + b.length ≤ t') (pos : Possible rows t v z R) :
    ∃ S, R ≤ S ∧ Possible rows t' v i S := by
  obtain ⟨P,a,lower,⟨len,clean,x,w,river,front,enter⟩,inactive⟩ := cut first.1 pos
  have loop : Route kept u u (i :: z :: b) := .cons last (.cons first middle.route)
  have apart : List.Disjoint (P :: a) (i :: z :: b) := by
    intro j hit use
    obtain ⟨v,on⟩ := loop.active use
    rw [inactive j hit] at on
    contradiction
  have simple : (i :: P :: (a ++ z :: b)).Nodup := by
    obtain ⟨oi,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr
      ⟨(List.nodup_cons.mp clean).2,tail,fun _ h _ m e => apart h (List.mem_cons_of_mem _ (e.symm ▸ m))⟩⟩
    intro mem
    rcases List.mem_append.mp (show i ∈ (P :: a) ++ z :: b from mem) with m|m
    · exact apart m (by simp)
    exact oi m
  have lift {j r s} (cmp : Before kept j r s) := listBefore_of_sublist (ss j) (sub j) cmp
  have joined : Before rows z w y := ⟨enter.1,(lift first).2.1,enter.2.2.trans (lift first).2.2⟩
  have right : Guarded rows (fun _ q => q ≠ v) w u (z :: b) :=
    .cons ⟨joined,(listBefore_ne first).symm⟩ (middle.mono (fun _ _ _ e => lift e) (fun _ _ h => h))
  refine ⟨P,lower,a ++ z :: b,?_,simple,x,u,river,front.append right,lift last⟩
  rw [List.length_append,List.length_cons]
  omega

end OnlineReachabilityPreservers.TerminalSequence
