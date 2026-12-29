prelude
import Uniform53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q β : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

theorem family_live (n P Q : J → Nat) (js : List J) (k : Nat) :
    0<(graphDraw n P Q js k).length := by
  unfold graphDraw
  induction js with
  | nil => exact Nat.succ_pos _
  | cons j js ih =>
    rw [sizeProduct]
    exact Nat.mul_pos (Bits46.live _ _ _ _ _ _) ih

theorem attempt_live (input K G : Graph N) (js : List J) (ts : J → List (Fin N))
    (D u W : Nat) : 0<(attempt input K G js ts D u W).length := by
  unfold attempt
  dsimp only
  split
  · exact Nat.succ_pos _
  · rw [List.length_map];exact family_live _ _ _ _ _

theorem draw_live {X Y : Type} {xs : List X} {next : X → List Y}
    (a : 0<xs.length) (b : ∀ x ∈ xs, 0<(next x).length) :
    0 < (thenDraw xs next).length := by
  have r : risk xs (fun _ => True) 0 0 := ⟨a,by simp⟩
  exact (Branch38.joint (Q:=fun _ => True) (b:=0) r b
    (fun x m _ => ⟨b x m,by simp⟩)).1

theorem no_fallback (input : Graph N) (pick : Picker N) (D u W fuel : Nat) (G K : Graph N) :
    safe (driver input pick D u W fuel G K) = driver input pick D u W fuel G K := by
  have h : 0 < (driver input pick D u W fuel G K).length := by
    cases fuel with
    | zero => rw [driver];exact Nat.succ_pos _
    | succ t =>
      rw [driver]
      apply draw_live (attempt_live _ _ _ _ _ _ _ _)
      rintro (S|Y) _
      · exact positive _
      · exact Nat.succ_pos _
  exact ite_eq_right (Nat.ne_of_gt h)
end Repair52
