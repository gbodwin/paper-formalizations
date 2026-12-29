prelude
import Result56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}
variable {f β ell : Nat}
open Branch38

variable (z : Tune N W h s B)

def perRound (G : Graph N) :=
  let Z := deck G h z.growth z.depth z.big z.enough
  let jobs := live (wireEnds Z) ((List.finRange _).flatMap (arcs Z))
  let pass := Repair52.sweep G (wireEnds Z) (fun G => Waves.path id G (length z.k h))
  N*N + probes pass z.t jobs

theorem perRound_le (G : Graph N) : perRound z G ≤ N*N + z.t*2^z.t := by
  have cv := ofPower _ (padded (G:=G) (h:=h) z.growth z.depth z.big z.enough)
  have bound := supply_bound LocalGraph.mem (JointCover.budget cv.overlap cv.degree)
  rw [LocalGraph.size] at bound
  apply Nat.add_le_add_left
  apply Nat.le_trans (search_calls ..)
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans bound (Nat.le_of_lt z.work))

def probesAll : Nat → Graph N → Nat
  | 0,_ => 0
  | fuel+1,G => perRound z G + match step z G with
    | some S => probesAll fuel (avoid G S)
    | none => 0

theorem visits (fuel : Nat) (G : Graph N) :
    probesAll z fuel G ≤ fuel*(N*N+z.t*2^z.t) := by
  induction fuel generalizing G with
  | zero => simp [probesAll]
  | succ i ih =>
    rw [probesAll,Nat.succ_mul,Nat.add_comm (i*_)]
    apply Nat.add_le_add (perRound_le z G)
    split
    · exact ih _
    · exact Nat.zero_le _

def splitBudget (N : Nat) := (N*N+1)*(N*N+(4*L N)*(2*N)^4)

theorem polynomial (nd : input.Nodup) (hn : 0<N) (rounds : z.t=4*L N) :
    probesAll z (input.length+1) input ≤ splitBudget N := by
  have sz := simple_size (phys:=id) LocalGraph.mem (fun _ _ m => m) input nd
  rw [LocalGraph.size] at sz
  have d : 2^L N≤2*N := by
    rw [L,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _))
  apply Nat.le_trans (visits ..)
  rw [rounds,Nat.mul_comm 4 (L N),Nat.pow_mul,Nat.mul_comm (L N) 4]
  exact Nat.mul_le_mul (Nat.succ_le_succ sz) (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d _)) _)
end Pure56
