import Spanning.StageBase
import Spanning.Cache

namespace Spanning.Stage.Start
open Memory.CPU Multi Color Finset
variable {n : ℕ}

/-- One degree probe and a store for each cache slot. The probe
tree is independent of the previous contents. -/
def cache (n : ℕ) :=
  Random.Port.degrees (n := n) (k := 0) (fun d => .done d)

theorem cache_run (I : Input n) :
    (cache n).run I = (I.degree,n) := by
  rw [cache,Random.Port.degrees_eq]
  simp [Tree.run]

def stats (d : Vertex n → ℕ) : List (Vertex n) → Memory.CPU.Task (ℕ × ℕ)
| [] => ⟨(0,n),2⟩
| v::xs => do
  let a ← stats d xs
  let t ← load d v
  let b ← lt t a.2
  let small ← test b
  let sum ← add t a.1
  iterate
  pure (sum, if small then t else a.2)

theorem stats_scan (d : Vertex n → ℕ) (xs : List (Vertex n)) (nd : xs.Nodup) :
    (stats d xs).steps = 7*xs.length+2 ∧
    (stats d xs).val.1 = ∑ v ∈ xs.toFinset, d v ∧
    ∀ k, k ≤ (stats d xs).val.2 ↔ k ≤ n ∧ ∀ v ∈ xs, k ≤ d v := by
  induction xs with
  | nil => simp [stats]
  | cons v xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    obtain ⟨cost,t,m⟩ := ih b
    simp only [stats,seq_val,seq_steps,ret_val,ret_steps,load,lt,test,add,iterate,cost,t,
      List.length_cons,List.toFinset_cons,sum_insert (show v ∉ xs.toFinset by simpa using a),decide_eq_true_eq]
    refine ⟨by omega,trivial,fun k => ?_⟩
    rw [List.forall_mem_cons]
    have e : (if d v < (stats d xs).val.2 then d v else (stats d xs).val.2) =
        min (d v) (stats d xs).val.2 := by split <;> omega
    rw [e,le_min_iff,m k,and_left_comm]

theorem stats_run (I : Input n) (hn : 2 ≤ n) :
    let a := stats I.degree (List.finRange n)
    a.steps = 7*n+2 ∧ a.val = (Scan.volume I.graph,minDegree I.graph hn) := by
  intro a
  obtain ⟨time,sum,minimum⟩ := stats_scan I.degree _ (List.nodup_finRange n)
  rw [List.length_finRange] at time
  have d : I.degree = deg I.graph := funext fun v => (Scan.degree_match I v).symm
  have all : (List.finRange n).toFinset = univ := by ext; simp
  rw [all,d] at sum
  refine ⟨time,Prod.ext ?_ ?_⟩
  · unfold a
    rw [d]
    exact sum
  · apply le_antisymm
    · have mem : minDegree I.graph hn ∈ univ.image (deg I.graph) := min'_mem _ _
      obtain ⟨v,_,u⟩ := mem_image.mp mem
      change a.val.2 ≤ minDegree I.graph hn
      rw [← u,← d]
      exact ((minimum _).mp le_rfl).2 v (List.mem_finRange _)
    · apply (minimum _).mpr
      refine ⟨(min_lower _ hn ⟨0,by omega⟩).trans ?_,fun v _ => ?_⟩
      · exact (show deg I.graph (⟨0,by omega⟩ : Vertex n) ≤ Fintype.card (Vertex n) from
          card_le_univ _).trans_eq (Fintype.card_fin _)
      · rw [d]
        exact min_lower I.graph hn v

end Spanning.Stage.Start
