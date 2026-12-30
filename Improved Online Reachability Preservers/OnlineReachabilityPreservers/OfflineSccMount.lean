import OnlineReachabilityPreservers.OfflineSccFrame

/-! Each embedded transition, including each return, is a single host transition. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open StackIndexEmbedding
open OfflineController (Port greedy divider)
variable (A : Prepare) (B : Lift)

noncomputable def mount_u (y : Mid) (z : Right) {start final : Left} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step A.code) ⟨some A.entry,A.init,start⟩
      (some ⟨none,A.init,final⟩) ticks) :
    Run A B (.prep A.entry) (box start y z [] []) .graphRev (box final y z [] []) ticks := by
  let tag := preTag A B
  let extra := box blank y z [] []
  have r := mountedReturn_run u tag .graphRev extra (base := A.code) (host := code A B) (fun _ => rfl) run
  have same (word : Left) : tapesAt u (fun i => (word i).map tag.writeSymbol) extra =
      box word y z [] [] := by
    funext port
    rcases port with i|i|i|i
    · change tapesAt u _ _ (u i) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      cases i <;> rfl
  change Run A B (.prep A.entry) (tapesAt u (fun i => (start i).map tag.writeSymbol) extra)
    .graphRev (tapesAt u (fun i => (final i).map tag.writeSymbol) extra) ticks at r
  rw [same,same] at r
  exact r

noncomputable def mount_v (x : Left) (z : Right) {start final : Mid} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step greedy.m) ⟨some greedy.main,greedy.initialState,start⟩
      (some ⟨none,greedy.initialState,final⟩) ticks) :
    Run A B (.prune greedy.main) (box x start z [] []) .seed (box x final z [] []) ticks := by
  let tag := coreTag A B
  let extra := box x blank z [] []
  have r := mountedReturn_run v tag .seed extra (base := greedy.m) (host := code A B) (fun _ => rfl) run
  have same (word : Mid) : tapesAt v (fun i => (word i).map tag.writeSymbol) extra =
      box x word z [] [] := by
    funext port
    rcases port with i|i|i|i
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · change tapesAt v _ _ (v i) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      cases i <;> rfl
  change Run A B (.prune greedy.main) (tapesAt v (fun i => (start i).map tag.writeSymbol) extra)
    .seed (tapesAt v (fun i => (final i).map tag.writeSymbol) extra) ticks at r
  rw [same,same] at r
  exact r

noncomputable def mount_w (x : Left) (y : Mid) {start final : Right} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step B.code) ⟨some B.entry,B.init,start⟩
      (some ⟨none,B.init,final⟩) ticks) :
    Run A B (.expand B.entry) (box x y start [] []) .connectors (box x y final [] []) ticks := by
  let tag := liftTag A B
  let extra := box x y blank [] []
  have r := mountedReturn_run w tag .connectors extra (base := B.code) (host := code A B) (fun _ => rfl) run
  have same (word : Right) : tapesAt w (fun i => (word i).map tag.writeSymbol) extra =
      box x y word [] [] := by
    funext port
    rcases port with i|i|i|i
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      rfl
    · change tapesAt w _ _ (w i) = _
      rw [tapesAt_image]
      exact List.map_id _
    · rw [tapesAt_extra _ _ _ (by intro j h; cases h)]
      cases i <;> rfl
  change Run A B (.expand B.entry) (tapesAt w (fun i => (start i).map tag.writeSymbol) extra)
    .connectors (tapesAt w (fun i => (final i).map tag.writeSymbol) extra) ticks at r
  rw [same,same] at r
  exact r

end OnlineReachabilityPreservers.OfflineScc
