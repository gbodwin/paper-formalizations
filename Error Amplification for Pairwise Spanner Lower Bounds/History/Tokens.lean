import History.Product
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
variable [NeZero u]
abbrev Request (m u k : ℕ) := Fin u × Fin u × Fin m × (Fin k → Fin m)
def left (q : Request m u k) : Fin k → all m u :=
  liftWord q.1 q.2.1 ((Clique.family m).start q.2.2)
def right (q : Request m u k) : Fin k → all m u :=
  liftWord q.1 q.2.1 ((Clique.family m).finish q.2.2)
def cross (q : Request m u k) (i : Fin k) := lift (left q) (right q) i
def charge (q : Request m u k) (i : Fin k) :=
  s(cross q i (vec (left q) i),cross q i (vec (right q) i))

lemma tagged (q : Request m u k) (i : Fin k) :
    (bip m u).Adj (vec (left q) i) (vec (right q) i) :=
  (show (0 : Fin 2) ≠ 1 by decide)

lemma recover (q r : Request m u k) (i j : Fin k) (he : charge q i = charge r j) : q = r := by
  have hr : i.val*k = j.val*k := by
    rcases Sym2.eq_iff.mp he with h|h <;> exact congrArg (lay _ _).level h.1
  have hij := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) hr)
  subst j
  unfold charge cross at he
  rw [(ends ..).1,(ends ..).2,(ends ..).1,(ends ..).2] at he
  obtain ⟨s,t⟩ : mix (left q) (right q) i.val = mix (left r) (right r) i.val ∧
      mix (left q) (right q) (i.val+1) = mix (left r) (right r) (i.val+1) := by
    rcases Sym2.eq_iff.mp he with h|h
    · exact ⟨ports_inj _ h.1,ports_inj _ h.2⟩
    · have a := congrFun (ports_inj _ h.1) i
      simp only [mix,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true] at a
      exact (show (0 : Fin 2) ≠ 1 by decide).elim (congrArg (fun x => x.val.1.2) a)
  have f (j : Fin k) (l : i ≤ j) : left q j = left r j := by
    simpa only [mix,ite_eq_right (not_lt_of_ge (show i.val ≤ j.val from l))] using congrFun s j
  have g (j : Fin k) (l : j ≤ i) : right q j = right r j := by
    simpa only [mix,ite_eq_left (Nat.lt_succ_of_le l)] using congrFun t j
  have ip := i.isLt
  let z : Fin k := ⟨0,by omega⟩
  let w : Fin k := ⟨k-1,by omega⟩
  have a : q.1 = r.1 := by
    have h := congrArg (fun x => x.val.2) (f w (by change i.val ≤ k-1; omega))
    change (if w.val+1 = k then q.1 else 0) = (if w.val+1 = k then r.1 else 0) at h
    rw [ite_eq_left (show w.val+1=k by change k-1+1=k; omega),ite_eq_left (show w.val+1=k by change k-1+1=k; omega)] at h
    exact h
  have b : q.2.1 = r.2.1 := congrArg (fun x => x.val.2) (g z (by exact Nat.zero_le _))
  have c (j : Fin k) (l : i ≤ j) : q.2.2.2 j = r.2.2.2 j :=
    congrArg (fun x => x.val.1.1) (f j l)
  have d (j : Fin k) (l : j ≤ i) : q.2.2.1 + q.2.2.2 j = r.2.2.1 + r.2.2.2 j :=
    congrArg (fun x => x.val.1.1) (g j l)
  have e := d i le_rfl
  rw [c i le_rfl] at e
  have h := add_right_cancel e
  refine Prod.ext a (Prod.ext b (Prod.ext h (funext fun j => ?_)))
  rcases le_total i j with l|l
  · exact c j l
  · have t' := d j l
    rw [h] at t'
    exact add_left_cancel t'
end
end History
