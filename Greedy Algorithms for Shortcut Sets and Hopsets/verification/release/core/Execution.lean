import Stop
namespace ShortcutRAM
open Cmd E

variable {c : Config} {m : Mem}

def start (c : Config) :=
  act c (prepare >>ₛ cover >>ₛ fourHop >>ₛ entries >>ₛ put 8 1 >>ₛ put 15 0)
    (load c c.input.size).1

def passes (c : Config) := min ((2^130+3)*(c.n+1)) (c.n*c.n+1)
def stage := guard (r 8) (tabulate >>ₛ testStop >>ₛ guard (r 8) select)
def states (c : Config) := times c 14 (stage.run c) (start c)
def before (c : Config) (k : Nat) := setReg c (states c k).1 14 k
def snapshot (c : Config) (k : Nat) := act c tabulate (before c k)
def tested (c : Config) (k : Nat) := act c testStop (snapshot c k)
def ready (c : Config) (k : Nat) := (r 8).eval c (before c k) ≠ 0

theorem loop_generic (c : Config) (t : Mem) (p : Cmd) (f : Nat) (e : E) :
    act c (loop 14 f e p) t = (times c 14 (p.run c) t (min (f*(c.n+1)) (e.eval c t))).1 := by
  simp only [act,Cmd.run]

theorem loop_eval (h : Room c) (t : Mem) (p : Cmd) :
    act c (loop 14 (2^130+3) (N*N+1) p) t =
    (times c 14 (p.run c) t (passes c)).1 := by
  have hh : c.n*c.n+1 ≤ 64+4*c.n+4*c.n*c.n+4*c.n*c.n*c.n := by
    rw [Nat.mul_assoc 4 c.n c.n]; omega
  have ex : (N*N+1).eval c t = c.n*c.n+1 := by
    change word c (word c (word c c.n * word c c.n) + word c 1) = _
    rw [h.fits (by omega : c.n ≤ _ + 4*c.n*c.n*c.n),
      h.fits (by omega : c.n*c.n ≤ _+4*c.n*c.n*c.n),h.fits (by omega : 1 ≤ _+4*c.n*c.n*c.n),h.fits hh]
  exact (loop_generic c t p (2^130+3) (N*N+1)).trans
    (congrArg (fun z => (times c 14 (p.run c) t (min ((2^130+3)*(c.n+1)) z)).1) ex)

theorem split_run (c : Config) :
    (run c.n c.input).1 =
    act c serialize (act c (loop 14 (2^130+3) (N*N+1) stage) (start c)) := by
  have base (p : Cmd) (q : Config) : (execute q p).1 = act q p (load q q.input.size).1 := rfl
  cases c
  unfold run
  rw [base]
  simp only [program,greedy,start,stage,doFor,seq_act]

theorem final_output (h : Room c) :
    (run c.n c.input).1 = act c serialize (states c (passes c)).1 :=
  (split_run c).trans (congrArg (act c serialize) (loop_eval h _ _))
theorem initial_active (h : Room c) : register (states c 0).1 8 = 1 ∧
    register (states c 0).1 15 = 0 := by
  change register (start c) 8 = 1 ∧ register (start c) 15 = 0
  unfold start
  have one (m : Mem) : (1:E).eval c m = 1 := h.fits (x:=1) (by omega)
  have zero (m : Mem) : (0:E).eval c m = 0 := h.fits (x:=0) (by omega)
  simp only [seq_act,put_act h (by decide : 15 ≤ 64),put_act h (by decide : 8 ≤ 64),zero,one]
  rw [get_other h (by decide) (by decide)]
  exact ⟨set_get h (by decide) (by omega),set_get h (by decide) (by omega)⟩

theorem at_pass (c : Config) (k : Nat) :
    (states c (k+1)).1 =
      if (r 8).eval c (before c k) = 0 then before c k else
      if (r 8).eval c (tested c k) = 0 then tested c k else act c select (tested c k) := by
  change act c stage (before c k) = _
  unfold stage
  rw [guard_act,seq_act,seq_act,guard_act]
  rfl

def Frozen (d : Nat) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 19

theorem unaffected {d : Nat} (hd : Frozen d) : avoids d stage = true ∧ d%256 ≠ 0 := by
  unfold Frozen at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem frozen (c : Config) (k d j : Nat) (hd : Frozen d) :
    rd (states c k).1 d j = rd (start c) d j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change rd (act c stage (before c k)) d j = _
    rw [frame _ _ _ (unaffected hd).1]
    exact (read_other (Ne.symm (unaffected hd).2)).trans ih

theorem initial_records (c : Config) (j : Nat) : rd (start c) 1 j = rd (load c c.input.size).1 1 j :=
  frame _ _ _ (by decide +kernel) j

theorem keep_chosen (c : Config) (k j : Nat) :
    rd (tested c k) 13 j = rd (states c k).1 13 j := by
  unfold tested snapshot before setReg
  rw [frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel),
    read_other (by decide : 0%256 ≠ 13%256)]

theorem quiet (h : Room c) (k : Nat) (hz : register (states c k).1 8 = 0) :
    ∀ t, k ≤ t → register (states c t).1 8 = 0 ∧
      ∀ j, rd (states c t).1 13 j = rd (states c k).1 13 j := by
  intro t ht
  induction ht with
  | refl => exact ⟨hz,fun _ => rfl⟩
  | @step t _ ih =>
    have a : register (before c t) 8 = 0 :=
      (get_other h (by decide) (by decide : 14 ≠ 8)).trans ih.1
    rw [at_pass,ite_eq_left (reg_of h (by decide) a (h.fits (by omega)))]
    exact ⟨a,fun j => (read_other (by decide : 0%256 ≠ 13%256)).trans (ih.2 j)⟩

/-- The graph-facing obligations for the numerical sweep. No assumptions
about the winning edge, its score, the test bit, or the serialized output. -/
def SafeRows (c : Config) (k : Nat) : Prop :=
  Bounded c (snapshot c k) ∧ (live c (snapshot c k) → EligibleSome c (tested c k))

structure RecordsChoice (c : Config) (k u v : Nat) : Prop where
  first : FirstMin c (tested c k) u v
  insert : ∀ j, rd (states c (k+1)).1 13 j =
    if u*c.n+v = j then 1 else rd (states c k).1 13 j
  log : let pos := word c (register (tested c k) 15)
        rd (states c (k+1)).1 21 pos = u ∧ rd (states c (k+1)).1 22 pos = v ∧
        rd (states c (k+1)).1 23 pos = score c (tested c k) u v

theorem observed_transport {s : Mem} (ht : Tables m s) (hb : Bounded c m) : Bounded c s := by
  intro i hi j hj
  have li (z : Nat) : (lit z).eval c s = (lit z).eval c m := by simp only [E.eval]
  have hn : (need (lit i) (lit j)).eval c s = (need (lit i) (lit j)).eval c m :=
    at_eq ht (by decide : 19%256 ≠ 0) (eqIx (li i) (li j))
  unfold observed
  rw [hn,eqPrice ht (li i) (li i) (li j)]
  exact hb _ hi _ hj

theorem one_round (h : Room c) (k : Nat) (hr : ready c k) (safe : SafeRows c k) :
    (live c (snapshot c k) → ∃ u v, RecordsChoice c k u v) ∧
    (¬ live c (snapshot c k) → ∀ t, k < t → ∀ j, rd (states c t).1 13 j = rd (states c k).1 13 j) := by
  have ht := stopped h safe.1
  have test : (r 8).eval c (tested c k) = if live c (snapshot c k) then 1 else 0 :=
    reg_of h (by decide) ht.2.2.2.2 (h.fits (by split <;> omega))
  constructor
  · intro hl
    have eq : (states c (k+1)).1 = act c select (tested c k) := by
      rw [at_pass,ite_eq_right hr,test,ite_eq_left hl,ite_eq_right (by decide : ¬(1:Nat)=0)]
    obtain ⟨u,v,hf,hi,hlog⟩ := choose_correct (m:=tested c k) h
      (priceBound (observed_transport ht.1 safe.1)) (safe.2 hl)
    exact ⟨u,v,hf,by intro j; rw [eq,hi,keep_chosen],by rw [eq]; exact hlog⟩
  intro hn t hk j
  have eq : (states c (k+1)).1 = tested c k := by
    rw [at_pass,ite_eq_right hr,test,ite_eq_right hn,ite_eq_left rfl]
  have hz : register (states c (k+1)).1 8 = 0 := by
    rw [eq]; exact ht.2.2.2.2.trans (ite_eq_right hn)
  rw [(quiet h _ hz t hk).2 j,eq,keep_chosen]
end ShortcutRAM
