prelude
import Work53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {N q : Nat} {G : Graph N} {J : Type} [DecidableEq J] {js : List J} {ts : J → List (Fin N)}

def drawWidth (p n : Nat) := Bits46.bits
  (Bits46.space (Bits46.coin p (6*n)) (LocalGraph.allPairs n))

theorem width_le {p n : Nat} (hp : p≤n) (hn : n≤N) :
    drawWidth p n ≤ n*n*(6*N+1)+1 := by
  let s := Bits46.space (Bits46.coin p (6*n)) (LocalGraph.allPairs n)
  have e : s ≤ 2^(n*n*(6*N+1)) := by
    rw [←LocalGraph.inventory]
    apply Bits46.space_width
    intro a _
    change p+(6*n-p+0)≤_
    rw [Nat.add_zero,Nat.add_sub_of_le (by omega)]
    apply Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=6*n)))
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ
      (Nat.le_trans (Nat.log2_le_self _) (Nat.mul_le_mul_left _ hn)))
  change s.log2+1 ≤ _
  apply Nat.succ_le_succ
  by_cases h : s=0
  · simp [h]
  apply Nat.le_of_lt_succ
  exact (Nat.log2_lt h).mpr (Nat.lt_of_le_of_lt e
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

def spend (G : Graph N) (js : List J) (ts : J → List (Fin N))
    (D u W : Nat) (g : Draw (order ts)) :=
  let I := chosen js ts W 1
  if (missing G I ts).isSome then 0 else
  let draws := LocalGraph.bits N * mass I (fun i => drawWidth (floorLoad W 1) (order ts i))
  let pass := sweep G (ends (vert ts)) (fun H => Waves.path id H (Host.span (D*u) (20*u)))
  draws + probes pass (4*L N) (labels I g)

def budget53 (N : Nat) :=
  LocalGraph.bits N * (N*N*N*(6*N+1)+N*N) + 4*L N*(N*N*N)

theorem per_call (pad : Padded G js ts q) (hq : q ≤ N) (D u W : Nat) (g : Draw (order ts)) :
    spend G js ts D u W g ≤ budget53 N := by
  obtain ⟨count,pairs,links⟩ := volume pad hq g W
  unfold spend budget53
  dsimp only
  split
  · exact Nat.zero_le _
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right (6*N+1) pairs) count)
    let I := chosen js ts W 1
    change mass I _ ≤ mass I _ * _ + I.length
    rw [← mscale,←Nat.mul_one I.length,←mconst,←mplus]
    apply mono
    intro i hi
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    exact width_le (of_decide_eq_true b)
      (Nat.le_trans ((pad.distinct _ a).length_le_of_subset (fun z _ => LocalGraph.mem z))
        (Nat.le_of_eq (LocalGraph.size N)))
  · exact Nat.le_trans (search_calls ..) (Nat.mul_le_mul_left _ (Nat.le_trans links pairs))

abbrev History (pick : Picker N) := (G : Graph N) × Draw (order (pick G).get)

theorem all_tapes {D β u x : Nat} {pick : Picker N} (valid : Valid pick D β u x)
    (W : Nat) (history : List (History pick)) (len : history.length ≤ N*N+1) :
    mass history (fun h => spend h.1 (List.finRange (pick h.1).length) (pick h.1).get D u W h.2)
      ≤ (N*N+1)*budget53 N := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  rw [← mconst]
  apply mono
  intro h _
  obtain ⟨_,_,qmax,_,pad,_⟩ := valid h.1
  exact per_call pad (Nat.le_trans qmax (Nat.min_le_left _ _)) .. 
end Repair52
