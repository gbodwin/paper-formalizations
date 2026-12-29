prelude
import Repair48
namespace Gap48
open JointCover Corridor PairLaw Sample
variable {r x N n L b W a P Q : Nat}

def Meets (W a : Nat) (f : LocalGraph.State n) :=
  ∀ i, W ≤ load id (LocalGraph.graph f) i*a

theorem hosts (hn : 0<n) (hw : 0<W) (hp : P≤Q) (hq : 0<Q) (hr : N*P≤W*Q) :
    count (ER n P Q) (Meets W a)*N ≤ (ER n P Q).length*(n*a) := by
  let i : Fin n := ⟨0,hn⟩
  have e : count (ER n P Q) (Meets W a)*W ≤
      mass (ER n P Q) (fun f => load id (LocalGraph.graph f) i*a) :=
    weighted (fun _ _ ok => ok i)
  rw [mscale] at e
  have t := Nat.mul_le_mul_right Q e
  rw [Nat.mul_right_comm _ a,Event38.mean hp] at t
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hw hq)
  calc
    _ = count (ER n P Q) (Meets W a)*W*Q*N := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ t
    _ = ((ER n P Q).length*((n-1)*a))*(N*P) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) hr

theorem middleUpper (p : 0<b) : len b L 6 ≤ 14*b := by
  have m : cluster b L 6 ⊆ inner b L := by
    intro z hz
    have h := member.mp hz
    rcases z with ⟨s,i⟩|⟨k,i⟩
    · cases s <;> simp [pos] at h <;> revert h <;> intro h <;> exact False.elim ((by decide : ¬ _) h)
    · exact Corridor.inside k i
  rw [←countInner (L:=L)]
  exact ((geometry p).nodes _).length_le_of_subset m

theorem wrongOrder (s : Scale r x N) (hp : P≤Q) (hq : 0<Q) (hr : N*P≤x^10*Q) :
    let n := len (x^30) L 6
    count (ER n P Q) (Meets (x^10) a)*x^50 ≤ (ER n P Q).length*(14*a) := by
  intro n
  have k := hosts (a:=a) (n:=n) ((geometry (Nat.pow_pos s.pos)).nonempty _)
    (Nat.pow_pos s.pos) hp hq hr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos s.pos (n:=30))
  calc
    _ = count (ER n P Q) (Meets (x^10) a)*N := by rw [Nat.mul_assoc,←Nat.pow_add,s.size]
    _ ≤ _ := k
    _ ≤ (ER n P Q).length*((14*x^30)*a) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (middleUpper (Nat.pow_pos s.pos)))
    _ = _ := by ac_rfl
end Gap48
