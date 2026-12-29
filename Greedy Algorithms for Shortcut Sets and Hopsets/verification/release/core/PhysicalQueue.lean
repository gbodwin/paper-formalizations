import Emit
namespace ShortcutRAM.Dense
open Pre Cache E Cmd
variable {c : Config} {d i : ℕ} {m : Mem}

def fifo (x : E) := put 5 0 >>ₛ pushBlock 0 (len x) >>ₛ
  each 4 fun i => guard (i <ₛ r 5) (blocks x (atWord 14 i) (atWord 15 i))
def chainCmd (x : E) := consecutive x >>ₛ fifo x
def pending (n l : ℕ) (e : Queue.Pair) :=
  (Queue.block n).run n ((Queue.block n).keep (0,l)) e

/-- The outstanding local refinement at the two nested queues.
Stale scratch slots and other bank-13 bits are allowed. -/
def QueueRefines (c : Config) :=
  ∀ d < slots c, ∀ m, staticRow c m d → ∀ u v : Fin c.n,
    selectedAt c (act c (fifo (r 3)) m) u v ↔ selectedAt c m u v ∨
      ∃ i j, pending c.n (size c d) (i,j) ∧ item c d i = u.val ∧ item c d j = v.val

def oneRow (c : Config) (d : ℕ) (u v : Fin c.n) :=
  ∃ i j, Queue.emits c.n (size c d) (i,j) ∧ item c d i = u.val ∧ item c d j = v.val

theorem oneRow_eq (c : Config) (d : ℕ) (u v : Fin c.n) :
    oneRow c d u v ↔ adjPrefix c d (size c d-1) u v ∨
      ∃ i j, pending c.n (size c d) (i,j) ∧ item c d i = u.val ∧ item c d j = v.val := by
  constructor
  · rintro ⟨i,j,h,mem⟩
    rcases h with ⟨eq,hj⟩|h
    · change i+1=j at eq; subst j; left
      exact ⟨i,by dsimp at hj;omega,mem⟩
    exact Or.inr ⟨i,j,h,mem⟩
  · rintro (⟨i,h,mem⟩|⟨i,j,h,mem⟩)
    · exact ⟨i,i+1,Or.inl ⟨rfl,by dsimp;omega⟩,mem⟩
    exact ⟨i,j,Or.inr h,mem⟩

theorem do_row (R : RangeOK c) (q : QueueRefines c) (hd : d < slots c) (s : staticRow c m d)
    (u v : Fin c.n) :
    selectedAt c (act c (chainCmd (r 3)) m) u v ↔ selectedAt c m u v ∨ oneRow c d u v := by
  have st : staticRow c (act c (consecutive (r 3)) m) d :=
    ⟨s.1.act (space c) _ (by decide) (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide),
      (reg_fixed (space c) _ _ (by decide)).trans s.2⟩
  rw [chainCmd,seq_act,q d hd _ st u v,neighbors R hd s,oneRow_eq,or_assoc]

def lists (c : Config) := act c (doFor 3 1 width extract) (solved c)
def post := entries >>ₛ put 8 1 >>ₛ put 15 0
theorem start_four (c : Config) :
    start c = act c post (act c fourHop (lists c)) := by
  rw [start_split,tailProg,seq_act];rfl

theorem start_lists (c : Config) : Static c (lists c) := by
  constructor
  · rw [slots,start_four,reg_fixed (space c) post _ (by decide +kernel),
      reg_fixed (space c) fourHop _ (by decide +kernel)]
  · intro b hb j
    rw [start_four,frame _ post _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel),
      frame _ fourHop _ (by rcases hb with rfl|rfl|rfl <;> decide +kernel)]

theorem empty_selection (c : Config) (u v : Fin c.n) : ¬selectedAt c (lists c) u v := by
  unfold selectedAt
  rw [lists,frame _ _ _ (by decide +kernel),solved,setup,seq_act,frame _ _ _ (by decide +kernel)]
  exact not_not_intro (zero_before c 13 (by decide) _)

theorem all_rows (R : RangeOK c) (q : QueueRefines c) : EmitsBank c := by
  have h := space c
  have w : width.eval c (lists c) = slots c :=
    (reg_eval h (by decide) (by rw [(start_lists c).1];have := R.width;omega)).trans (start_lists c).1
  let I (k : ℕ) (m : Mem) := Static c m ∧ ∀ u v : Fin c.n,
    selectedAt c m u v ↔ ∃ d < k, oneRow c d u v
  suffices I (slots c) (act c fourHop (lists c)) by
    intro u v
    rw [start_four,frame _ post _ (by decide +kernel)]
    exact this.2 u v
  apply bounded_loop c 3 _ w R.width chainCmd I
  · exact ⟨start_lists c,fun u v => by simp [empty_selection c u v]⟩
  intro d hd t p
  let z := setReg c t 3 d
  have s : staticRow c z d :=
    ⟨p.1.reg h (by decide) (by decide) d,set_small h (hd.trans_le R.width) t (by decide)⟩
  refine ⟨s.1.act h _ (by decide +kernel)
    (by intro b hb;rcases hb with rfl|rfl|rfl <;> decide +kernel),?_⟩
  intro u v
  have old : selectedAt c z u v ↔ selectedAt c t u v := by
    unfold selectedAt z setReg;rw [read_other (by decide : 0%256 ≠ 13%256)]
  rw [do_row R q hd s,old,p.2]
  constructor
  · rintro (⟨i,hi,e⟩|e)
    · exact ⟨i,by omega,e⟩
    exact ⟨d,by omega,e⟩
  · rintro ⟨i,hi,e⟩
    by_cases a : i=d
    · subst i;exact Or.inr e
    exact Or.inl ⟨i,by omega,e⟩
end ShortcutRAM.Dense
