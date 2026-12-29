import BanksMachine
namespace DynamicSpanners.Regroup.Link.Cycle
open Buffered Finset
variable {n : ℕ}

abbrev Root (n : ℕ) := Option (Replica (Fin n))
abbrev View (n : ℕ) := Root n × Root n

def roots (m : Machine n) : View n × ℕ :=
  let a := choose m.left.fleet
  let b := choose m.right.fleet
  ((a.1,b.1),1+a.2+b.2)

def visible (c : Settings) (p : View n) : G n := shown c.d p.1 ∪ shown c.d p.2

def checkEdge (c : Settings) (p : View n) (e : Arc n) :=
  let a := probe c.d p.1 e
  let b := probe c.d p.2 e
  (a.1 || b.1,1+a.2+b.2)

def joined (c : Settings) (us : Samples n) (s : Pair (Fin n)) :=
  chooseLive c.d (bank c us s.old).fleet ∪ chooseLive c.d (bank c us s.new).fleet

theorem roots_ok {c : Settings} (hp : 0<c.K) (us : Samples n) (s : Pair (Fin n)) :
    let q := roots (realize c us s)
    q.2 ≤ 3+2*us.length ∧ visible c q.1 = joined c us s ∧
    ∀ e, ((checkEdge c q.1 e).1 = true ↔ Adj (visible c q.1) e.1 e.2) ∧
      (checkEdge c q.1 e).2 ≤ 1+2*queryBudget := by
  have aux (l : Log (Fin n)) := choice c.d _ (bank_ok hp us l).2.2.1
  obtain ⟨a,p,k⟩ := aux s.old
  obtain ⟨b,q,l⟩ := aux s.new
  rw [(bank_ok hp us s.old).2.1] at a
  rw [(bank_ok hp us s.new).2.1] at b
  dsimp only [roots,realize,visible,joined,checkEdge]
  refine ⟨by omega,by rw [p,q],?_⟩
  intro e
  obtain ⟨u,v⟩ := k e
  obtain ⟨w,t⟩ := l e
  refine ⟨?_,by omega⟩
  rw [Bool.or_eq_true,u,w]
  simp only [Adj,mem_union];tauto

def nextEdit (c : Settings) (m : Machine n) (e : Arc n) :=
  let a := turn c m e
  let b := roots a.1
  (a.1,b.1,a.2+b.2)

def perEdit (c : Settings) (r : ℕ) := 6 + 3*budget c r + 2*r

def visibleAt (c : Settings) (us : Samples n) (E : ℕ → Arc n) (i : ℕ) :=
  visible c (roots (machine c us E i)).1

def Accounted (c : Settings) (us : Samples n) (E : ℕ → Arc n) (r : ℕ) :=
  ∀ i, let m := machine c us E i
    let z := nextEdit c m (E i)
    m.left.master.1.graph ∪ m.right.master.1.graph = play E i ∧
    z.1 = machine c us E (i+1) ∧ visible c z.2.1 = visibleAt c us E (i+1) ∧
    z.2.2 ≤ perEdit c r ∧ ∀ e, ((checkEdge c z.2.1 e).1 = true ↔
      Adj (visibleAt c us E (i+1)) e.1 e.2) ∧ (checkEdge c z.2.1 e).2 ≤ 1+2*queryBudget

theorem accounted {c : Settings} (hp : 0<c.K) (us : Samples n) (E : ℕ → Arc n) :
    Accounted c us E us.length := by
  intro i m z
  let v := (E 0).1
  let s := logs v E i
  have before : m = realize c us s := machine_eq hp us v E i
  have after : (turn c m (E i)).1 = realize c us (logs v E (i+1)) := machine_eq hp us v E (i+1)
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · rw [before]
    dsimp only [realize]
    rw [(bank_ok hp us s.old).1,(bank_ok hp us s.new).1]
    exact (logs_ok v E i).1
  · have a : (turn c m (E i)).2 ≤ 3+3*budget c us.length := by
      rw [before];exact (turn_ok hp us v s _).2
    have b := (roots_ok hp us (logs v E (i+1))).1
    dsimp only [z,nextEdit,perEdit];rw [after];omega
  · change ∀ e, ((checkEdge c (roots (turn c m (E i)).1).1 e).1 = true ↔
      Adj (visible c (roots (turn c m (E i)).1).1) e.1 e.2) ∧ (checkEdge c (roots (turn c m (E i)).1).1 e).2 ≤ 1+2*queryBudget
    rw [after]
    exact (roots_ok hp us _).2.2
end DynamicSpanners.Regroup.Link.Cycle
