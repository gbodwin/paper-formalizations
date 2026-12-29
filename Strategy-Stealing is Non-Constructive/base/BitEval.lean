import BitTape
namespace Steal.Code.Tapes

abbrev Work := List Bits
abbrev Timed := Bits × Nat

/-- A comparison can sweep both unary operands and rewind. For a lookup
    additionally charge two complete passes over the data and a rewind
    of the dimension counter per row. The estimates include restoring
    read heads. Time is an upper charge, never computed by the machine. -/
def localCharge (n d a b : Bits) :=
  20 * (n.length + d.length + a.length + b.length + (n.length+1)*(n.length+1) + 1)

def combine (n d : Bits) (fn : Bits → Bits → Bits) (a b : Timed) : Timed :=
  (fn a.1 b.1,a.2+b.2+localCharge n d a.1 b.1)
def flag (b : Bool) : Bits := if b then [true] else []
def one (x : Bits) := equal x [true]
def atIndex (r : Work) (k : Nat) := r[k]?.getD []

def runTerm (n d : Bits) (r : Work) : Term → Timed
| .const v => (marks v,2*(v+1))
| .dim => (n,2*(n.length+1))
| .idx k => (atIndex r k,k+1+2*(atIndex r k).length)
| .inc x => let t := runTerm n d r x; (true::t.1,t.2+1)
| .read x y => combine n d (lookup n d) (runTerm n d r x) (runTerm n d r y)
| .eq x y => combine n d (fun a b => flag (equal a b)) (runTerm n d r x) (runTerm n d r y)
| .conj x y => combine n d (fun a b => flag (one a && one b)) (runTerm n d r x) (runTerm n d r y)
| .disj x y => combine n d (fun a b => flag (one a || one b)) (runTerm n d r x) (runTerm n d r y)

theorem flags (b : Bool) : flag b = marks (bit b) := by cases b <;> rfl
theorem one_eq (i : Nat) : one (marks i) = (i == 1) := equal_ok i 1
theorem atIndex_eq (r : List Nat) (k : Nat) :
    atIndex (r.map marks) k = marks (r[k]?.getD 0) := by
  unfold atIndex; rw [List.getElem?_map]; cases r[k]? <;> rfl

abbrev exec (a : Table) (r : List Nat) := runTerm (marks a.n) (data a) (r.map marks)
theorem value (a : Table) (r : List Nat) (e : Term) :
    (exec a r e).1 = marks (e.val a r) := by
  unfold exec
  induction e <;> simp only [runTerm,Term.val,combine,atIndex_eq, *,lookup_ok,equal_ok,one_eq,flags,marksInc]

theorem dataLen (a : Table) : (data a).length = a.n*(a.n*2) := by
  unfold data
  rw [flatten_len _ _ (a.n*2) ?_,List.length_finRange]
  intro i
  rw [flatten_len _ _ 2 (fun _ => rfl),List.length_finRange]

def unitCost (n K : Nat) := 100*(n + n*(n*2) + K + (n+1)*(n+1) + 1)
theorem charge (a : Table) (r : List Nat) (v : Valid a r) (K : Nat) (x y : Term)
    (hx : x.overhead ≤ K) (hy : y.overhead ≤ K) :
    localCharge (marks a.n) (data a) (exec a r x).1 (exec a r y).1 ≤ unitCost a.n K := by
  have := termBound a r v x
  have := termBound a r v y
  unfold localCharge unitCost
  rw [value,value,marksLen,marksLen,marksLen,dataLen]
  omega

theorem combine_bound (u x y t w c : Nat) (hx : x ≤ t) (hy : y ≤ w) (hc : 1 ≤ c)
    (bx : t ≤ x*u) (by' : w ≤ y*u) (bc : c ≤ u) :
    x+y+1 ≤ t+w+c ∧ t+w+c ≤ (x+y+1)*u := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem calc_cost (a : Table) (r : List Nat) (v : Valid a r) (e : Term)
    (K : Nat) (lim : e.overhead ≤ K) :
    e.cost ≤ (exec a r e).2 ∧ (exec a r e).2 ≤ e.cost * unitCost a.n K := by
  have big : 2*(a.n+K+1) ≤ unitCost a.n K := by unfold unitCost; omega
  induction e with
  | const i =>
    change i ≤ K at lim
    change 1 ≤ 2*(i+1) ∧ 2*(i+1) ≤ 1*unitCost a.n K
    omega
  | dim =>
    change 1 ≤ 2*((marks a.n).length+1) ∧ _ ≤ 1*unitCost a.n K
    rw [marksLen]; simp only [exec,runTerm,marksLen]; omega
  | idx k =>
    have t := termBound a r v (.idx k)
    simp only [Term.val,Term.overhead] at t
    simp only [exec,runTerm,atIndex_eq,marksLen,Term.cost,Nat.add_mul,Nat.one_mul]
    have h : k ≤ k*unitCost a.n K := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | inc x ih =>
    rw [Term.overhead] at lim
    obtain ⟨l,u⟩ := ih (by omega)
    change x.cost+1 ≤ (exec a r x).2+1 ∧ _ ≤ (x.cost+1)*unitCost a.n K
    rw [Nat.add_mul,Nat.one_mul]
    change _ ∧ (exec a r x).2+1 ≤ _
    omega
  | read x y ih jh | eq x y ih jh | conj x y ih jh | disj x y ih jh =>
    rw [Term.overhead] at lim
    have hl : x.overhead ≤ K := by omega
    have hr : y.overhead ≤ K := by omega
    exact combine_bound _ _ _ _ _ _ (ih hl).1 (jh hr).1
      (by unfold localCharge; omega) (ih hl).2 (jh hr).2 (charge a r v K x y hl hr)
end Steal.Code.Tapes
