prelude
import Work56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}
variable {f β ell : Nat}
open Branch38

open Event38 Select49 Duo47 ClusterLaw
variable {I : Type} [DecidableEq I] {g : I → LocalGraph.E N} {jobs : List I}
variable {H : Nat}

def calls (g : I → LocalGraph.E N) (G : Graph N) (r H : Nat) : Nat → List I → Nat
  | 0,_ => 0
  | i+1,J => J.length + calls g G r H i (Pack55.pack g G r H J).1

theorem count (i : Nat) (nd : jobs.Nodup) : calls g G r H i jobs ≤ i*jobs.length := by
  induction i generalizing jobs with
  | zero => simp [calls]
  | succ i ih =>
    obtain ⟨X,p,e,a,_⟩ := Pack55.checked g G nd r H
    rw [calls,e,Nat.succ_mul,Nat.add_comm (i*_)]
    exact Nat.add_le_add_left (Nat.le_trans (ih (nd.sublist a)) (Nat.mul_le_mul_left _ a.length_le)) _

variable {J : Type} [DecidableEq J] {js : List J} {ts : J → List (Fin N)}

def spent (G : Graph N) (js : List J) (ts : J → List (Fin N)) (W B H q : Nat)
    (d : Draw (order ts)) :=
  let U := floorLoad W B
  let I := chosen js ts W B
  let i := (N*W).log2+1
  let bits := LocalGraph.bits N * mass I (fun j => drawWidth U (order ts j))
  let own := mass I (fun j =>
    calls (Pad.via (vert ts j) id) G (1*B*H) H (1*i) (LocalGraph.graph (d j)))
  bits + own + calls (ends (vert ts)) G (q*B*H) H (2*i) (labels I d)

def drawBudget (N : Nat) :=
  LocalGraph.bits N * (N*N*N*(6*N+1)+N*N) + 3*L N*(N*N*N) + 2*(3*L N)*(N*N*N)

theorem tapes (pad : Padded G js ts q) (qn : q≤N) (pw : 0<W) 
    (top : W≤N*N) (d : Draw (order ts)) :
    spent G js ts W B H q d ≤ drawBudget N := by
  let U := floorLoad W B
  let I := chosen js ts W B
  have pu : 0<U := Nat.succ_pos _
  obtain ⟨size,pairs,links⟩ := volume pad qn d U
  have e : chosen js ts U 1 = I := by unfold I chosen;rw [Repair52.one pu]
  rw [e] at size pairs links
  have small : N*W < 2^(3*L N) := by
    rw [Nat.mul_comm 3,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ top)
    rw [←Nat.mul_assoc,←Nat.pow_two,←Nat.pow_succ]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  have hn : 0<N := by by_cases z : N=0;subst N;simp at top;omega;omega
  have el : (N*W).log2+1 ≤ 3*L N := (Nat.log2_lt (Nat.ne_of_gt (Nat.mul_pos hn pw))).mpr small
  have nd : (labels I d).Nodup := Grid.uniqJoin (pad.clean.filter _) Sigma.fst
    (fun j => Grid.uniqMap (LocalGraph.simple (d j)) (ClusterLaw.injective j)) (ClusterLaw.tagged d)
  unfold spent drawBudget
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.le_trans (count _ nd)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ el) (Nat.le_trans links pairs)))
  · apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right (6*N+1) pairs) size)
    change mass I _ ≤ mass I _ * _ + I.length
    rw [← mscale,←Nat.mul_one I.length,←mconst,←mplus]
    apply mono
    intro j hj
    obtain ⟨a,b⟩ := List.mem_filter.mp hj
    exact width_le (of_decide_eq_true b)
      (Nat.le_trans ((pad.distinct _ a).length_le_of_subset (fun z _ => LocalGraph.mem z))
        (Nat.le_of_eq (LocalGraph.size N)))
  · apply Nat.le_trans _ (Nat.mul_le_mul el pairs)
    rw [Nat.mul_comm ((N*W).log2+1),←mscale]
    apply mono
    intro j _
    rw [Nat.one_mul ((N*W).log2+1),Nat.mul_comm (order ts j * _)]
    apply Nat.le_trans (count _ (LocalGraph.simple (d j)))
    apply Nat.mul_le_mul_left
    rw [LocalGraph.graph,← LocalGraph.inventory]
    exact List.length_filter_le _ _
end Pure56
