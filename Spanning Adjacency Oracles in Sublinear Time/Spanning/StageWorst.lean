import Spanning.StageTime
import Spanning.StageRoot
import Spanning.StageBound

namespace Spanning.Stage
open Multi Scan GeneralRead Finset
variable {n : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n}

def worst (n : ℕ) :=
  let j := rounds n
  setupFee n+9+(Nat.clog 2 n+1)*(fee n j (2*base .three n*j) (worstScan n j)+14)

theorem fee_mono {k u x y : ℕ} (n j : ℕ) (a : k ≤ u) (b : x ≤ y) :
    fee n j k x ≤ fee n j u y := by
  unfold fee limit Prepare.budget
  gcongr

theorem optimal_time {z : Seeds I m (base m n)} (ok : Success I hn m (base m n) z) :
    (loop I hn m (base m n) z).steps ≤ worst n := by
  obtain ⟨T,a,x,v⟩ := certificates ok
  let b := base .three n
  let j := rounds n
  let cap := fee n j (2*b*j) (worstScan n j)+14
  refine (loop_steps hn z).trans (Nat.add_le_add le_rfl ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right cap (axis_count I.graph (base m n)))
  refine le_trans (sum_le_sum (g := fun _ => cap) ?_) (by simp [Indices])
  intro i _
  obtain ⟨u,h⟩ := (v i).2.2.2.2.2
  exact Nat.add_le_add_right (h.trans (fee_mono _ _
    (Nat.mul_le_mul_right j (Nat.mul_le_mul_left _ (base_le_square hn m)))
    (worst_scan hn (scale_pos hn i) u))) _

def Target (I : Input n) (hn : 2 ≤ n) (m : Mode) (z : Seeds I m (base m n)) :=
  let q := loop I hn m (base m n) z
  q.steps ≤ worst n ∧ ∃ H, Checks m I q.val H ∧ Spanner I.graph H m.stretch ∧
    H.card ≤ coefficient n * n * base m n

theorem roots (I : Input n) (hn : 2 ≤ n) (m : Mode) :
    rare (n^92) (Target I hn m) := by
  apply (all_layers I hn m (base m n)).weaken
  intro z ok
  obtain ⟨H,t,p⟩ := loop_graph ok
  exact ⟨optimal_time ok,H,t,optimal_size p⟩

theorem corollary_4_6 (I : Input n) (hn : 2 ≤ n) :
    rare (n^92) (Target I hn .three) := roots I hn .three

theorem corollary_5_8 (I : Input n) (hn : 2 ≤ n) :
    rare (n^92) (Target I hn .five) := roots I hn .five

end Spanning.Stage
