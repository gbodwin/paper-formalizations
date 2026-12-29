import Tariff
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

variable {q : ShortcutRAM.Dense.Layout} {S : Schedule} {V G : Edges}
def pool (w : Pair → ℕ) (xs : List Pair) := (xs.map w).sum

theorem drop_jobs (law : Law S V G (0,0)) (jobs : Jobs S V (x::xs)) :
    Jobs S V (xs ++ (S.children x).filter S.active) ∧
    bill S (xs ++ (S.children x).filter S.active) < bill S (x::xs) := by
  obtain ⟨v,a⟩ := jobs x (by simp)
  constructor
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact jobs _ (List.mem_cons_of_mem _ h)
    obtain ⟨mem,act⟩ := List.mem_filter.mp h
    exact ⟨law.down x v a _ mem,act⟩
  have := law.cost x v a
  have := filter_le S (S.children x)
  simp only [bill,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
  omega

theorem trim (law : Law S V G (0,0)) (jobs : Jobs S V xs)
    (enough : bill S xs ≤ k) (more : k ≤ l) : S.run k xs = S.run l xs := by
  induction k generalizing xs l with
  | zero =>
    have h := jobs.bound law
    rw [List.length_eq_zero_iff.mp (by omega : xs.length=0)]
    exact funext fun e => propext (iff_of_false (run_nil _ _ e) (run_nil _ _ e))
  | succ k ih =>
    cases xs with
    | nil => exact funext fun e => propext (iff_of_false (run_nil _ _ e) (run_nil _ _ e))
    | cons x xs =>
      obtain ⟨next,decr⟩ := drop_jobs law jobs
      cases l with
      | zero => omega
      | succ l =>
        funext e
        rw [Schedule.run,Schedule.run,ih next (by omega) (show k ≤ l by omega)]

theorem pool_filter (w : Pair → ℕ) (xs : List Pair) (p : Pair → Bool) :
    pool w (xs.filter p) ≤ pool w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    unfold pool at *
    rw [List.filter_cons];split <;> simp only [List.map_cons,List.sum_cons] <;> omega

theorem queue_time (hq : q.OK) (law : Law S V G (0,0)) (r' f : ℕ)
    (hr : r' ≤ 64) (ne : r'≠q.tail) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (lim : k ≤ 2*c.n) (body : E → Cmd)
    (P : Mem → Prop) (init : P m) (reset : ∀ t, P t → ∀ j, P (setReg c t r' j))
    (p : ShortcutRAM.Dense.Tape q m 0 xs) (h : Jobs S V xs) (enough : bill S xs ≤ k)
    (w : Pair → ℕ)
    (step : ∀ i t x ys, P t → register t r'=i → ShortcutRAM.Dense.Tape q t i (x::ys) →
      i+(x::ys).length ≤ 2*c.n → V x → S.active x = true →
      let z := act c (body (r r')) t
      P z ∧ ShortcutRAM.Dense.Tape q z (i+1) (ys ++ (S.children x).filter S.active) ∧
        time c (body (r r')) t + pool w (S.children x) ≤ w x) :
    time c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m ≤
      bound.work+7+24*k+pool w xs := by
  let I := fun j t z => P t ∧ ∃ ys, waiting q t j ys ∧ Jobs S V ys ∧ bill S ys+j ≤ k ∧
    z+pool w ys ≤ 1+24*j+pool w xs
  suffices ∃ z, I k (act c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m) z ∧
      time c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m = bound.work+6+z by
    obtain ⟨z,⟨_,ys,_,_,_,le⟩,eq⟩ := this;omega
  apply loop_meter r' f he hk _ I
  · exact ⟨init,xs,.inl p,h,enough,by simp⟩
  rintro j hj t z ⟨inv,ys,wait,jobs,budget,paid⟩
  have h := space c
  let u := setReg c t r' j
  have l : Fits c j := by unfold Fits;omega
  have reg : register u r'=j := set_get h hr l
  have tail : register u q.tail = register t q.tail := get_other h hr ne
  have small : j+ys.length ≤ 2*c.n := by have := jobs.bound law;omega
  have high : register t q.tail ≤ j+ys.length := wait.elim (fun b => b.1.le)
    (fun b => b.2.trans (Nat.le_add_right _ _))
  have rt : q.tail ≤ 64 := by rcases hq with rfl|rfl <;> decide
  dsimp only
  rw [guard_act,guard_cost,test_lt,readR hr reg l,readR rt tail (by unfold Fits;omega),
    show (r r' <ₛ r q.tail).work = 12 from rfl]
  cases ys with
  | nil =>
    simp only [List.length_nil,add_zero] at high
    simp only [ite_eq_right (not_lt.mpr high),ite_true]
    exact ⟨reset _ inv _,[],.inr ⟨rfl,tail.le.trans (by omega)⟩,jobs,by simp [bill];omega,by omega⟩
  | cons x ys =>
    have tape := wait.resolve_right (by simp)
    have go : j < register t q.tail := by rw [tape.1,List.length_cons];omega
    simp only [ite_eq_left go,ite_eq_right Nat.one_ne_zero]
    obtain ⟨v,active⟩ := jobs x (by simp)
    obtain ⟨next,b,e⟩ := step j u x ys (reset _ inv _) reg (tape.reg hq c hr ne j) small v active
    obtain ⟨nextJobs,decr⟩ := drop_jobs law jobs
    refine ⟨next,_,.inl b,nextJobs,by omega,?_⟩
    have := pool_filter w (S.children x) S.active
    simp only [pool,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at paid e this ⊢
    unfold u at e
    omega
end ShortcutRAM.Fast
