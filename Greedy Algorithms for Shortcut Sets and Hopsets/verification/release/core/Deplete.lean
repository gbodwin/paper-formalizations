import UnitLoop
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow DirectedPaths Pre CanonicalSegments SimpleGraph Cache
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {d i k r : ℕ}

structure Draining (c : Config) (k i : ℕ) (m : Mem) (r : ℕ)
    (f : Flow (graph c) k r) (P : Fin i → UnitPath (Fin c.n)) : Prop where
  total : i+r=k
  reward : reward_ok c m
  current : ∀ a b, amount c m a b = f.amount a b
  empty : ∀ d, i ≤ d → d < k → Stored c m d []
  legal : ∀ j, Allowed (ChainCoverFlow.edge (graph c)) (P j)
  saved : ∀ j, Stored c m j.val (marks (P j))
  count : ∀ a b, amtAt c a b = f.amount a b + ∑ j,ChainCoverFlow.traverse (P j) a b

def stageOK (c : Config) (k i : ℕ) (m : Mem) :=
  ∃ r, ∃ f : Flow (graph c) k r, ∃ P : Fin i → UnitPath (Fin c.n), Draining c k i m r f P

theorem drain_step (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (hk : k ≤ c.n)
    (hi : i < k) (s : stageOK c k i m) :
    stageOK c k (i+1) (act c (extract (ShortcutRAM.r 3)) (setReg c m 3 i)) := by
  obtain ⟨r,f,P,h⟩ := s
  cases r with
  | zero => have := h.total;omega
  | succ r =>
    let z := setReg c m 3 i
    have re : reward_ok c z := by
      intro x y
      unfold z setReg
      rw [read_other (by decide : 0%256 ≠ 6%256)]
      exact h.reward x y
    have am : ∀ a b, amount c z a b = f.amount a b := by
      intro a b
      unfold amount z setReg
      rw [read_other (by decide : 0%256 ≠ 7%256)]
      exact h.current a b
    have same : sameLists m z := sameReg _ _ _ _
    have lt := hi.trans_le hk
    obtain ⟨q,st⟩ := unit_loop hn ac lt (set_small (space c) lt _ (by decide)) re
      ((h.empty i le_rfl hi).frame same) am
    let Q := Fin.snoc (n:=i) (α:=fun _ => UnitPath (Fin c.n)) P q
    refine ⟨r,leftover st.used,Q,?_,st.reward,by simp [leftover],?_,?_,?_,?_⟩
    · have := h.total;omega
    · intro d hd dk
      exact st.rest d (dk.trans_le hk) (by omega) [] (by simp) ((h.empty d (by omega) dk).frame same)
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Q,Fin.snoc_last];exact st.path
      · simp only [Q,Fin.snoc_castSucc];exact h.legal i
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Q,Fin.snoc_last,Fin.val_last];exact st.tape
      · simp only [Q,Fin.snoc_castSucc,Fin.val_castSucc]
        exact st.rest _ (j.isLt.trans lt) (ne_of_lt j.isLt) _
          (trace_bound ac (h.legal j)) ((h.saved j).frame same)
    · intro a b
      rw [h.count,Fin.sum_univ_castSucc]
      simp only [Q,Fin.snoc_last,Fin.snoc_castSucc,leftover]
      have := st.used a b
      omega

theorem begin_drain (ok : Valid c) (hn : 8 ≤ c.n) (h : Feasible c k) :
    stageOK c k 0 (solved c) := by
  refine ⟨k,h.flow ok hn,Fin.elim0,by simp,reward_start ok hn,?_,?_,fun j => j.elim0,
    fun j => j.elim0,?_⟩
  · intro a b
    have bd := h.bound a b
    rw [cap_exact ok hn] at bd
    have wk := (width_bound ok hn).2
    have le : amtAt c a b ≤ c.n := by
      unfold capacity at bd
      split_ifs at bd <;> omega
    simp only [Feasible.flow,amount]
    change word c (amtAt c a b) = amtAt c a b
    exact (space c).fits (by omega)
  · intro d _ _
    refine ⟨?_,by simp⟩
    rw [lengthAt,solved,frame _ setup _ (by decide +kernel)]
    have z : ∀ i, rd (load c i).1 11 d = 0 := by
      intro i
      induction i with
      | zero => simp [load,rd]
      | succ i ih =>
        simp only [load];split
        · exact ih
        rw [read_other (by decide : 1%256 ≠ 11%256),ih]
    rw [raw,z,(space c).fits (x:=0) (by omega)];rfl
  · intro a b
    simp only [Feasible.flow,Finset.univ_eq_empty,Finset.sum_empty,add_zero]

theorem drained (ok : Valid c) (hn : 8 ≤ c.n) (ac : Acyclic (graph c)) (h : Feasible c k) :
    stageOK c k k (lists c) := by
  have le : k ≤ c.n := h.width ▸ (width_bound ok hn).2
  have eq : register (solved c) 1 = k := by
    have ee := (start_lists c).1
    rw [lists,reg_fixed (space c) _ _ (by decide +kernel)] at ee
    exact ee.trans h.width
  have w : width.eval c (solved c) = k :=
    (reg_eval (space c) (by decide) (by rw [eq];omega)).trans eq
  apply bounded_loop c 3 _ w le extract (stageOK c k) (begin_drain ok hn h)
  exact fun _ hi _ p => drain_step hn ac le hi p
end ShortcutRAM.Dense
