import Spanning.SingleFast

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f j d w : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {B : Banks n L} {s : State (Vertex n)} {E : Finset (Edge n)}

def Inside (E : Finset (Edge n)) : Code (Edge n) → Prop
| .stop none => True
| .stop (some e) => e ∈ E
| .ask m _ g => ∀ i < m, Inside E (g i)

theorem inside_fixed {p : Code (Edge n)} (h : Inside E p) (x : Seed j w d)
    {e : Edge n} (out : fixed x p = some e) : e ∈ E := by
  induction p generalizing d with
  | stop y =>
    rw [fixed] at out
    subst y
    exact h
  | ask m _ g ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [fixed] at out
      cases t : Random.choose m (x 0) with
      | none => rw [t] at out;contradiction
      | some k =>
        rw [t] at out
        exact ih k (h _ (chosen_lt t)) (fun i : Fin d => x i.succ) out

theorem inside_pick {m : ℕ} {g : ℕ → Code (Edge n)} (h : ∀ i < m, Inside E (g i)) :
    Inside E (pick m g) := by
  unfold pick
  split
  · exact h
  · trivial

theorem inside_source (v : Machine.Valid M I s b) (large : n ≤ 2^L) (j : ℕ) :
    Inside (State.pool I.graph s b) (source I M b L j) := by
  let next := fun e : Edge n => fun _ : ℕ => Program.stop (some e)
  have per (t : ℕ) (i : ℕ) (hi : i ∈ indices (vertices s b) I.degree) :
      Inside (State.pool I.graph s b) (runAt I M b L next t i) := by
    induction t generalizing i with
    | zero => trivial
    | succ t ih =>
      rw [runAt,row]
      apply inside_pick
      intro z hz
      have hx := (mem_group.mp ((v.data.group i).read z hz).1).1
      apply inside_pick
      intro u _
      split
      · apply inside_pick
        intro k hk
        have he := (mem_filter.mp (incident_mem I hx hk)).1
        unfold orient
        apply inside_pick
        intro r _
        split
        · exact he
        · apply inside_pick
          exact fun l hl => ih _ (bin_inside v large hl).1
      · exact ih i hi
  apply inside_pick
  exact fun _ hz => per _ _ (bin_inside v large hz).1

theorem valid_emission (h : Limits n L R) (z : Safe a H b L f) (stage : b < L)
    (r : Register.Represents a.index B) (m : Models a M.store) (v : Machine.Valid M I s b)
    (x : Stream (L+L)) {e : Edge n} (out : Emits B a I b x e) : e ∈ State.pool I.graph s b := by
  obtain ⟨j,y⟩ := out
  simp only [stageOut,run_eq h z stage r,outcome m] at y
  exact inside_fixed (inside_source v h.basic.2.2.1 j) _ y

end Spanning.Memory.Single
