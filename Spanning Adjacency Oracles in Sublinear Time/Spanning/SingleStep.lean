import Spanning.SingleLimit

namespace Spanning.Memory.Single
open Sampling Sampling.Machine Random Bounds CPU Register Finset
variable {n L R b f : ℕ} {I : Input n} {M : Machine n} {a : Live (Vertex n)}
  {H : RAM.Heap} {s : State (Vertex n)} {e : Edge n}

theorem retained_of_success (m : Models a M.store) (v : Machine.Valid M I s b)
    (ok : e ∈ State.successes I.graph s b) : Retained a b (some e) := by
  have t := (v.data.test (mem_filter.mp ok).1).mpr ok
  simpa only [Retained,hit,Memory.view,useful,m.1,(m.2.1 _).2.2] using t

def scale (n L : ℕ) := (height n+13)*(12*L+32)

theorem per_step (h : Limits n L R) (o : Order n) (C : Cells n L)
    (z : Safe (Register.view o.base C) H b L (f+1)) (stage : b < L)
    (m : Models (Register.view o.base C) M.store) (v : Machine.Valid M I s b)
    (ok : e ∈ State.successes I.graph s b) :
    let t := changeCells C I.degree o b H (some e)
    Safe (Register.view o.base t.val.1) t.val.2 b L f ∧
    Models (Register.view o.base t.val.1) (M.step I b e).1.store ∧
    Machine.Valid (M.step I b e).1 I (s.merge e) b ∧
    t.steps+8 ≤ 2^b * scale n L := by
  intro t
  let a := Register.view o.base C
  have d : ∀ x, I.degree x < 2^L := fun x => (I.degree_small x).trans_le h.basic.2.2.1
  have r := retained_of_success m v ok
  obtain ⟨p,c⟩ := change_view h o C z I stage r
  obtain ⟨eq,w⟩ := maintain_spec a I.degree o b H (some e) d h.nLarge
  obtain ⟨p1,p2⟩ := Prod.mk.inj (p.trans eq)
  obtain ⟨y,link⟩ := update_cells z.live h.nLarge I o stage r
  obtain ⟨mv,_,_⟩ := commit_ok m I.degree o b (some e)
  refine ⟨?_,?_,(v.step_ok ok).1,?_⟩
  · rw [p1,p2]
    exact next_cells z y (tree_cells z.heap _) stage.le link (RAM.update_cost ..)
  · rw [p1]
    exact mv
  · have u (x : Vertex n) : amount a (isHere a b x) x < 2^(b+1) := by
      unfold amount
      split
      next t => exact (of_decide_eq_true t).2
      next => exact Nat.two_pow_pos _
    have y1 := u e.1
    have y2 := u e.2
    have y3 := source_small r
    change a.table.count (a.names (if isHere a b e.1 then e.1 else e.2)) < _ at y3
    have ub : (commit a I.degree o b (some e)).2+1 ≤ 10*2^b+height n+2 := by
      rw [commit,Memory.merge]
      rw [pow_succ] at y1 y2 y3
      dsimp only
      omega
    have t1 : t.steps ≤ (10*2^b+height n+2)*(12*L+32) :=
      c.le.trans (w.trans (Nat.mul_le_mul_right _ ub))
    have pos := Nat.two_pow_pos b
    have ub' : 10*2^b+height n+2+1 ≤ 2^b*(height n+13) := by
      have low := Nat.le_mul_of_pos_left (height n) pos
      rw [Nat.mul_add]
      omega
    unfold scale
    rw [← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ ub')
    rw [Nat.succ_mul]
    omega

end Spanning.Memory.Single
