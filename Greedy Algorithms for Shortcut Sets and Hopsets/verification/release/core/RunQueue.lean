import Ink
namespace ShortcutRAM.Dense
open GreedyShortcuts Pre Cache E Cmd Queue
variable {c : Config} {m t u : Mem} {d i j k a l : ℕ} {xs ys : List Pair} {x : Pair}

variable {q : Layout} {S : Schedule} {V G : Edges}
def Jobs (S : Schedule) (V : Edges) (xs : List Pair) :=
  ∀ x ∈ xs, V x ∧ S.active x = true

theorem Jobs.bound (h : Jobs S V xs) (law : Law S V G (0,0)) : xs.length ≤ bill S xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    obtain ⟨v,a⟩ := h x (by simp)
    have e := law.cost x v a
    simp only [List.length_cons,bill,List.map_cons,List.sum_cons] at *
    omega

def waiting (q : Layout) (t : Mem) (i : ℕ) (xs : List Pair) :=
  Tape q t i xs ∨ (xs=[] ∧ register t q.tail ≤ i)

theorem run_nil (S : Schedule) (k : ℕ) (e : Pair) : ¬ S.run k [] e := by
  cases k <;> simp [Schedule.run]

theorem simulate (hq : q.OK) (law : Law S V G (0,0)) (r' f : ℕ)
    (hr : r' ≤ 64) (ne : r'≠q.tail) {bound : E} (he : bound.eval c m = k)
    (hk : k ≤ f*(c.n+1)) (lim : k ≤ 2*c.n) (body : E → Cmd)
    (P : Mem → Prop) (init : P m) (reset : ∀ t, P t → ∀ j, P (setReg c t r' j))
    (p : Tape q m 0 xs) (h : Jobs S V xs) (enough : bill S xs ≤ k)
    (step : ∀ i t x ys, P t → register t r'=i → Tape q t i (x::ys) →
      i+(x::ys).length ≤ 2*c.n → V x → S.active x = true →
      let z := act c (body (r r')) t
      P z ∧ Tape q z (i+1) (ys ++ (S.children x).filter S.active) ∧ Ink c d t z (S.localEdge x)) :
    Ink c d m (act c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m)
      (S.run k xs) := by
  let I := fun j t => P t ∧ ∃ ys, waiting q t j ys ∧ Jobs S V ys ∧ bill S ys+j ≤ k ∧
    ∀ u v, (selectedAt c t u v ∨ project c d (S.run (k-j) ys) u v) ↔
      (selectedAt c m u v ∨ project c d (S.run k xs) u v)
  suffices I k (act c (doFor r' f bound (fun j => guard (j <ₛ r q.tail) (body j))) m) by
    obtain ⟨_,ys,_,_,_,eq⟩ := this
    intro u v;simpa [project,Schedule.run] using eq u v
  apply loopInv c r' f he hk _ I
  · exact ⟨init,xs,.inl p,h,enough,fun _ _ => by simp⟩
  rintro j hj t ⟨inv,ys,wait,jobs,budget,eq⟩
  have h := space c
  let z := setReg c t r' j
  have l : Fits c j := by unfold Fits;omega
  have reg : register z r'=j := set_get h hr l
  have tail : register z q.tail = register t q.tail := get_other h hr ne
  have small : j+ys.length ≤ 2*c.n := by have := jobs.bound law;omega
  have high : register t q.tail ≤ j+ys.length := wait.elim (fun b => b.1.le)
    (fun b => b.2.trans (Nat.le_add_right _ _))
  have rt : q.tail ≤ 64 := by rcases hq with rfl|rfl <;> decide
  have old (a b : Fin c.n) : selectedAt c z a b ↔ selectedAt c t a b := by
    unfold selectedAt z setReg;rw [read_other (by decide : 0%256≠13%256)]
  rw [guard_act,test_lt,readR hr reg l,readR rt tail (by unfold Fits;omega)]
  cases ys with
  | nil =>
    simp only [List.length_nil,add_zero] at high
    rw [ite_eq_right (not_lt.mpr high),ite_eq_left rfl]
    refine ⟨reset _ inv _,[],.inr ⟨rfl,tail.le.trans (by omega)⟩,jobs,by simp [bill];omega,fun a b => ?_⟩
    rw [old,← eq a b]
    simp [project,run_nil]
  | cons x ys =>
    have tape := wait.resolve_right (by simp)
    have go : j < register t q.tail := by rw [tape.1,List.length_cons];omega
    rw [ite_eq_left go,ite_eq_right Nat.one_ne_zero]
    obtain ⟨v,active⟩ := jobs x (by simp)
    obtain ⟨next,b,e⟩ := step j z x ys (reset _ inv _) reg (tape.reg hq c hr ne j) small v active
    refine ⟨next,_,.inl b,?_,?_,fun a b => ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hy|hy
      · exact jobs _ (List.mem_cons_of_mem _ hy)
      obtain ⟨mem,act⟩ := List.mem_filter.mp hy
      exact ⟨law.down x v active _ mem,act⟩
    · have := law.cost x v active
      have := filter_le S (S.children x)
      simp only [bill,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
      omega
    rw [e,old,←eq a b,show k-j=k-(j+1)+1 by omega,or_assoc,←project_or]
    simp only [Schedule.run]
end ShortcutRAM.Dense
