import BanksChance
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Logical dictionary with one new ticket per instruction. Only the active
interval may be read. Stale tickets are immaterial and can be recycled at reset. -/
structure Tickets (V : Type*) where
  front : ℕ
  tail : ℕ
  data : ℕ → Option (Instr V)

def Tickets.agree (q : Tickets V) (l : List (Instr V)) :=
  q.front + l.length = q.tail ∧ ∀ i, i < l.length → q.data (q.front+i) = l[i]?

def send (q : Tickets V) (z : Instr V) : Tickets V :=
  {q with data := Function.update q.data q.tail (some z),tail := q.tail+1}

def pop (q : Tickets V) : Tickets V := {q with front := q.front+1}

omit [LinearOrder V] [Fintype V] in
theorem enqueue {q : Tickets V} {l : List (Instr V)} (h : q.agree l) (z : Instr V) :
    (send q z).agree (l++[z]) := by
  refine ⟨by simp [send,←h.1,Nat.add_assoc],?_⟩
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases m : i < l.length
  · have nz : q.front+i ≠ q.tail := by have := h.1;omega
    simp only [send,Function.update_of_ne nz,List.getElem?_append_left m,h.2 i m]
  · have eq : i=l.length := by omega
    subst i
    simp [send,h.1]

omit [LinearOrder V] [Fintype V] in
theorem dequeue {q : Tickets V} {z : Instr V} {l : List (Instr V)} (h : q.agree (z::l)) :
    q.front < q.tail ∧ q.data q.front = some z ∧ (pop q).agree l := by
  have a := h.1
  rw [List.length_cons] at a
  refine ⟨by omega,by simpa using h.2 0 (by simp),by dsimp [pop];omega,?_⟩
  intro i hi
  have b := h.2 (i+1) (by simp [hi])
  rw [List.getElem?_cons_succ] at b
  simpa only [pop,show q.front+1+i=q.front+(i+1) by omega] using b

structure Pipe (V : Type*) where
  core : Server V
  scan : Cursor V
  line : Tickets V

def Matches (p : Pipe V) (w : Engine V) :=
  p.core=w.core ∧ p.scan=w.scan ∧ p.line.agree w.fifo

def pump (S : Finset V) (p : Pipe V) : Pipe V :=
  if h : p.scan.todo.Nonempty then
    {p with core := execute S p.core (p.scan.makeTask (p.scan.todo.min' h)),scan := p.scan.skip h}
  else if p.line.front < p.line.tail then
    match p.line.data p.line.front with
    | none => p
    | some z => ⟨execute S p.core (head z),cursor S (raw p.core) z,pop p.line⟩
  else p

theorem pump_ok {p : Pipe V} {w : Engine V} (h : Matches p w) (S : Finset V) :
    Matches (pump S p) (pulse S w) ∧ (pump S p).line.tail = p.line.tail := by
  obtain ⟨g,s,t⟩ := p
  obtain ⟨a,b,l⟩ := w
  obtain ⟨rfl,rfl,q⟩ := (show g=a ∧ s=b ∧ t.agree l from h)
  dsimp only [pump,pulse]
  split
  · exact ⟨⟨rfl,rfl,q⟩,rfl⟩
  · cases l with
    | nil =>
      have n : ¬t.front<t.tail := by have := q.1;simp at this;omega
      rw [ite_eq_right n];exact ⟨⟨rfl,rfl,q⟩,rfl⟩
    | cons z zs =>
      obtain ⟨v,f,r⟩ := dequeue q
      rw [ite_eq_left v,f];exact ⟨⟨rfl,rfl,r⟩,rfl⟩

def pumpMany (S : Finset V) (p : Pipe V) : ℕ → Pipe V
  | 0 => p
  | k+1 => pump S (pumpMany S p k)

theorem many_ok {p : Pipe V} {w : Engine V} (h : Matches p w) (S : Finset V) (k : ℕ) :
    Matches (pumpMany S p k) (pulses S w k) ∧ (pumpMany S p k).line.tail = p.line.tail := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := pump_ok ih.1 S
    exact ⟨a,b.trans ih.2⟩

def feed (P : ℕ) (S : Finset V) (p : Pipe V) (z : Instr V) :=
  pumpMany S {p with line := send p.line z} (1+P)

def indexed (K d x P : ℕ) (E : ℕ → Edge V) (xs : List V) : ℕ → Pipe V
  | 0 => ⟨(boot K d x xs).machine.core,stopped V,⟨0,0,fun _ => none⟩⟩
  | t+1 => feed P (seed x xs d) (indexed K d x P E xs t) (wire K d E t)

theorem indexed_ok (K d x B P : ℕ) (E : ℕ → Edge V) (xs : List V) (t : ℕ) :
    let p := indexed K d x P E xs t
    let w := live K d x B P E xs t
    Matches p w.machine ∧ p.line.tail = t ∧ w.debt ≤ t*Fintype.card V := by
  induction t with
  | zero => exact ⟨⟨rfl,rfl,rfl,fun i h => False.elim (Nat.not_lt_zero i h)⟩,rfl,by simp [live,tape,through,boot]⟩
  | succ t ih =>
    let p := indexed K d x P E xs t
    let w := live K d x B P E xs t
    let z := wire K d E t
    have eq : live K d x B P E xs (t+1) = tick B P w z := by
      rw [live,tape,through,List.foldl_append];rfl
    have matchPost : Matches {p with line := send p.line z} (post w.machine z) :=
      ⟨ih.1.1,ih.1.2.1,enqueue ih.1.2.2 z⟩
    have S : w.palette = seed x xs d := (live_eq K d x B P E xs t).1
    dsimp only
    rw [eq,indexed,feed,← S]
    obtain ⟨m,b⟩ := many_ok matchPost w.palette (1+P)
    refine ⟨m,b.trans (congrArg Nat.succ ih.2.1),?_⟩
    have lim : w.debt ≤ t*Fintype.card V := ih.2.2
    rw [Nat.succ_mul]
    dsimp only [tick]
    split <;> omega
end DynamicSpanners.Regroup.Link.Cycle
