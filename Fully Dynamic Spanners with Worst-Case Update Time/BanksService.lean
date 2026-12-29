import BanksIndex
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def Trail (s : Stack V) : List (Instr V) → Prop
  | [] => Thin 92 s
  | z::zs => Thin 92 s ∧ Trail (drive s z) zs

theorem here {s : Stack V} {l : List (Instr V)} (h : Trail s l) : Thin 92 s := by
  cases l with
  | nil => exact h
  | cons z zs => rw [Trail] at h;exact h.1

theorem extend {s : Stack V} {l : List (Instr V)} {z : Instr V}
    (h : Trail s l) (p : Thin 92 (drive (l.foldl drive s) z)) : Trail s (l++[z]) := by
  induction l generalizing s with
  | nil => exact ⟨h,p⟩
  | cons y ys ih =>
    rw [Trail] at h
    exact ⟨h.1,ih h.2 p⟩

def Valid (w : Engine V) := Sound w.core ∧ Clean w.scan ∧ Trail (raw w.core) w.fifo

def probeLoad (S : Finset V) (w : Engine V) :=
  if h : w.scan.todo.Nonempty then loadOf S w.core (w.scan.makeTask (w.scan.todo.min' h))
  else match w.fifo with
    | [] => 0
    | z::_ => loadOf S w.core (head z)

theorem pulse_bound (S : Finset V) {w : Engine V} (h : Valid w) :
    Valid (pulse S w) ∧ probeLoad S w ≤ cap := by
  obtain ⟨a,b,c⟩ := h
  unfold pulse probeLoad
  split
  next p =>
    obtain ⟨e,q⟩ := b (w.scan.todo.min' p)
    have eq : raw (execute S w.core (w.scan.makeTask (w.scan.todo.min' p))) = raw w.core := by
      rcases q with q|q <;> rw [q] <;> rfl
    obtain ⟨v,t⟩ := executed S w.core (w.scan.makeTask (w.scan.todo.min' p)) a
      (by rw [eq];exact here c)
    exact ⟨⟨v,b,by simpa only [eq] using c⟩,t⟩
  next =>
    cases e : w.fifo with
    | nil => exact ⟨⟨a,b,c⟩,Nat.zero_le _⟩
    | cons z zs =>
      rw [e,Trail] at c
      obtain ⟨v,t⟩ := executed S w.core (head z) a (by rw [begin_ok];exact here c.2)
      exact ⟨⟨v,cursor_clean S _ z,by dsimp only;rw [begin_ok];exact c.2⟩,t⟩

/-- One constant-size service batch and one record batch per incidence-block
and per old and new ordered key. Executable counter, separate from the state. -/
def pulseWork (S : Finset V) (w : Engine V) : ℕ → ℕ
  | 0 => 0
  | j+1 => pulseWork S w j + (1+probeLoad S (pulses S w j))

theorem service_bound (S : Finset V) {w : Engine V} (h : Valid w) (j : ℕ) :
    Valid (pulses S w j) ∧ pulseWork S w j ≤ j*(1+cap) := by
  induction j with
  | zero => exact ⟨h,by simp [pulseWork]⟩
  | succ j ih =>
    have q := pulse_bound S ih.1
    rw [pulseWork,Nat.succ_mul]
    exact ⟨q.1,Nat.add_le_add ih.2 (Nat.add_le_add_left q.2 _)⟩

def tickWork (P : ℕ) (w : Replica V) (z : Instr V) :=
  4 + pulseWork w.palette (post w.machine z) (1+P)

def slotBudget (P : ℕ) := 4+(1+P)*(1+cap)

theorem slot_bound {K : ℕ} (hp : 0<K) (d x B P : ℕ) (E : ℕ → Edge V) (xs : List V)
    (t : ℕ) :
    let w := live K d x B P E xs t
    Valid w.machine ∧ tickWork P w (wire K d E t) ≤ slotBudget P := by
  have add (i : ℕ) :
      let w := live K d x B P E xs i
      Valid w.machine → Valid (post w.machine (wire K d E i)) := by
    intro w a
    refine ⟨a.1,a.2.1,extend a.2.2 ?_⟩
    change Thin 92 (drive (target w.machine) _)
    have eq : target w.machine = state K d E i := (live_eq K d x B P E xs i).2.2.2.1
    rw [eq]
    have next := state_thin hp d E (i+1)
    unfold state tape at *
    rw [through,List.foldl_append] at next
    exact next
  have sound (i : ℕ) : Valid (live K d x B P E xs i).machine := by
    induction i with
    | zero =>
      have p := state_thin hp d E 0
      have base : Thin 92 (view K (start V)) := p
      refine ⟨⟨?_,?_⟩,?_,base⟩
      · intro e;exact (congrArg Finset.card (index_inv (seed x xs d) _ e)).le.trans (keys_bound base.1 ..)
      · intro e;exact (congrArg Finset.card (index_inv (seed x xs d) _ e)).le.trans (keys_bound base.2 ..)
      · intro v;exact ⟨(v,v),.inl rfl⟩
    | succ i ih =>
      have v := add i ih
      rw [live,tape,through,List.foldl_append]
      exact (service_bound (live K d x B P E xs i).palette v (1+P)).1
  intro w
  exact ⟨sound t,Nat.add_le_add_left (service_bound w.palette (add t (sound t)) (1+P)).2 _⟩
end DynamicSpanners.Regroup.Link.Cycle
