import Spanning.StageDegreeFee

namespace Spanning.Stage
open Multi Color Scan GeneralRead Finset
variable {n c : ℕ} {I : Input n} {hn : 2 ≤ n}

theorem degree_time {z : Seeds I .five (base .five n)} (cp : 0 < c)
    (reg : Regime I.graph (cutoff I hn .five) c)
    (ok : Success I hn .five (base .five n) z) :
    (loop I hn .five (base .five n) z).steps ≤
      n*(2*c*base .five n)*multiplier (Nat.clog 2 n) := by
  let b := 2*c*base .five n
  let j := rounds n
  have p := (base_spec .five hn).1
  have bp : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) cp) p
  have le : base .five n ≤ b := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) cp)
  have S := (certificates ok)
  obtain ⟨T,a,x,v⟩ := S
  let cap := fee n j (2*b*j) (degreeScan n j b)+14
  apply le_trans _ (degree_worst hn bp)
  refine (loop_steps hn z).trans (Nat.add_le_add le_rfl ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right cap (axis_count I.graph (base .five n)))
  refine le_trans (sum_le_sum (g := fun _ => cap) ?_) (by simp [Indices])
  intro i _
  obtain ⟨u,h⟩ := (v i).2.2.2.2.2
  have scale : cutoff I hn .five ≤ 2*levelAt I .five i :=
    lower (cutoff_threshold I.graph hn (base .five n)) i
  have s := degree_scan (scale_pos hn i) u (regime_cap hn scale reg)
  exact Nat.add_le_add_right (h.trans (fee_mono _ _
    (Nat.mul_le_mul_right j (Nat.mul_le_mul_left _ le)) s)) _

def Faster (I : Input n) (hn : 2 ≤ n) (c : ℕ) (z : Seeds I .five (base .five n)) :=
  let q := loop I hn .five (base .five n) z
  q.steps ≤ n*(2*c*base .five n)*multiplier (Nat.clog 2 n) ∧
    ∃ H, Checks .five I q.val H ∧ Spanner I.graph H 5 ∧
      H.card ≤ coefficient n * n * base .five n

theorem degree_remark (I : Input n) (hn : 2 ≤ n) (cp : 0 < c)
    (reg : Regime I.graph (cutoff I hn .five) c) :
    rare (n^92) (Faster I hn c) := by
  apply (all_layers I hn .five (base .five n)).weaken
  intro z ok
  obtain ⟨H,t,p⟩ := loop_graph ok
  exact ⟨degree_time cp reg ok,H,t,optimal_size p⟩

theorem edge_form (I : Input n) (δ c : ℕ) :
    Regime I.graph δ c ↔
      2*I.graph.card ≤ n*(c*base .five n)^2 ∨ (base .five n)^2 ≤ c*δ := by
  rw [Regime,average_input]

end Spanning.Stage
