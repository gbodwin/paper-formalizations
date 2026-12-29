prelude
import Live53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {V E A : Type} [DecidableEq V] [DecidableEq E] [DecidableEq A]

omit [DecidableEq E] in
theorem table_size (g : E → V × V) (G : List E) (x : V) (i : Nat) :
    (Waves.wave g G x i).length ≤ 1+i*(G.length*2) := by
  induction i with
  | zero => simp [Waves.wave]
  | succ i ih =>
    have small (a b : V) (e : E) : (Waves.extend (Waves.wave g G x i) a b e).length≤1 := by
      unfold Waves.extend;split <;> simp
    rw [Waves.wave,List.length_append,Nat.succ_mul,← Nat.add_assoc,List.length_flatMap]
    apply Nat.add_le_add ih
    rw [← mconst]
    apply mono
    intro e _
    rw [List.length_append]
    exact Nat.add_le_add (small _ _ _) (small _ _ _)

omit [DecidableEq V] in
theorem shorten (G : List E) (g : A → V × V)
    (find : List E → V × V → Option (List E)) (xs : List A) :
    (sweep G g find xs).rest.length ≤ xs.length := by
  induction xs with
  | nil => simp [sweep]
  | cons a xs ih =>
    rw [sweep,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

def probes (pass : List A → Pass A E) : Nat → List A → Nat
  | 0, _ => 0
  | j+1, xs =>
    let a := pass xs
    xs.length + if a.done.length < a.rest.length then 0 else probes pass j a.rest

omit [DecidableEq V] in
theorem search_calls (G : List E) (g : A → V × V)
    (find : List E → V × V → Option (List E)) (j : Nat) (xs : List A) :
    probes (sweep G g find) j xs ≤ j*xs.length := by
  induction j generalizing xs with
  | zero => simp [probes]
  | succ j ih =>
    rw [probes,Nat.succ_mul,Nat.add_comm (j*_)]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (shorten ..))

variable {N W q : Nat} {G : Graph N} {J : Type}
    {js : List J} {ts : J → List (Fin N)}

theorem volume (pad : Padded G js ts q) (hq : q ≤ N)
    (g : Draw (order ts)) (W : Nat) :
    let I := chosen js ts W 1
    let pairs := mass I (fun i => order ts i * order ts i)
    I.length≤N*N ∧ pairs ≤ N*N*N ∧ (labels I g).length≤pairs := by
  let I := chosen js ts W 1
  have sizes : ∀ i ∈ I, order ts i ≤ N := by
    intro i hi
    exact Nat.le_trans ((pad.distinct _ (List.mem_filter.mp hi).1).length_le_of_subset
      (fun z _ => LocalGraph.mem z)) (Nat.le_of_eq (LocalGraph.size N))
  have net : mass I (order ts) ≤ N*N := by
    let ones := fun i (z : Fin N) => if z ∈ ts i then 1 else 0
    apply Nat.le_trans (m:=mass I (fun i => mass (LocalGraph.vs N) (ones i)))
    · apply mono
      intro i hi
      have h := pad.distinct i (List.mem_filter.mp hi).1
      have sub : ts i ⊆ (LocalGraph.vs N).filter (fun z => decide (z ∈ ts i)) :=
        fun z hz => List.mem_filter.mpr ⟨LocalGraph.mem z,decide_eq_true hz⟩
      apply Nat.le_trans (h.length_le_of_subset sub)
      suffices hh : ∀ l : List (Fin N), (l.filter (fun z => decide (z ∈ ts i))).length ≤ mass l (ones i) from hh _
      intro l
      induction l with
      | nil => simp [mass]
      | cons y ys ih =>
        by_cases a : y ∈ ts i <;> simp [mass,ones,a] at ih ⊢ <;> omega
    · rw [swapMass I (LocalGraph.vs N) ones]
      apply Nat.le_trans (mono (z:=fun _ => N) (fun z _ =>
        Nat.le_trans (filter_mass _ _ _) (Nat.le_trans (pad.overlap z) hq)))
      rw [mconst,LocalGraph.size];exact Nat.le_refl _
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_trans _ net
    change I.length ≤ _
    rw [←Nat.mul_one I.length,←mconst]
    apply mono
    intro i hi
    exact Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp hi).2)
  · apply Nat.le_trans _ (Nat.mul_le_mul_right N net)
    rw [← mscale]
    exact mono (fun i hi => Nat.mul_le_mul_left _ (sizes i hi))
  · rw [labels,List.length_flatMap]
    apply mono
    intro i _
    rw [wires,List.length_map,LocalGraph.graph,←LocalGraph.inventory]
    exact List.length_filter_le _ _
end Repair52
