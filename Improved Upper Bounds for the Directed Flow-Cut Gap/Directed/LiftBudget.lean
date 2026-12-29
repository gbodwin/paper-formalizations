import Directed.LiftOracle
namespace Directed.Potential
open Height Poly Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) (l : Tags (Fintype.card V)) (p : Plan V)
    {S : Solver} {w : Work} {c d k : ℕ}

def Writes (S : Solver) (w : Work) :=
  ∀ {m n} (q : Instance m n) {x : Fin n → ℚ}, S q = some x → ∀ j, bits (x j) ≤ w q

def base (c d n k : ℕ) := c * (capacity (jointRows n) (jointCols n) k + 1)^d
def unit (c d n k : ℕ) :=
  c * (capacity (n+1) n (hintBits n k (base c d n k)) + 1)^d

def tagWork (w : Work) (j : ℕ) :=
  w (hintQuery G U a b B (Emit.index V) (trial l j) (price p.1))

def invoice (w : Work) (j : ℕ) :=
  w (query G U a b B) + (∑ i ∈ range (j+1), tagWork G U a b B l p w i) + tagWork G U a b B l p w j

theorem priced_call (r : Polynomial S w c d) (o : Writes S w)
    (m : Small k (4*B)) (q : request G U a b B S = some p) :
    Valid G U a b B p ∧ ∀ i, bits (price p.1 i) ≤ base c d (Fintype.card V) k := by
  obtain ⟨v,t⟩ := reduction G U a b B r m
  change Solved G U a b B (request G U a b B S) at v
  rw [q] at v
  refine ⟨v,?_⟩
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp q
  intro i
  exact (o (query G U a b B) e (indexJC (Emit.index V) (.inl (.inl i)))).trans t

theorem meter (r : Polynomial S w c d) (o : Writes S w) (m : Small k (4*B))
    (q : request G U a b B S = some p) :
    let n := Fintype.card V
    let h := (priced_call G U a b B p r o m q).1
    let j := firstHit G U a b B l p S r.correct h
    let y := solution G U a b B l p S r.correct h
    Accepted G U a b B p (oraclePacket G U a b B l p S r.correct h) ∧
    extent p y ≤ max (base c d n k) (unit c d n k) ∧
    j ≤ 2^(n*(n+1)) ∧
    invoice G U a b B l p w j ≤ base c d n k + (j+2)*unit c d n k := by
  intro n h j y
  have s := (priced_call G U a b B p r o m q).2
  have hc (i) : Small (base c d n k) (price p.1 i) := (input _).mono (s i)
  have tc (i) : tagWork G U a b B l p w i ≤ unit c d n k :=
    (hint_call G U a b B (Emit.index V) (trial l i) h.project m hc r).2
  have val := (solution_spec G U a b B l p S r.correct h).1
  have sz (i) : bits (y i) ≤ unit c d n k :=
    (o (hintQuery G U a b B (Emit.index V) (trial l j) (price p.1)) val i).trans (tc j)
  have z : j ≤ 2^(n*(n+1)) :=
    (first_eq G U a b B l p S r.correct h).le.trans (scan_spec G U a b B l h).1
  refine ⟨oracle_ok G U a b B l p S r.correct h,
    max_le_max (Finset.sup_le fun i _ => s i) (Finset.sup_le fun i _ => sz i),z,?_⟩
  have sum : ∑ i ∈ range (j+1), tagWork G U a b B l p w i ≤ (j+1)*unit c d n k :=
    (sum_le_sum (fun i _ => tc i)).trans_eq (by rw [sum_const,card_range,smul_eq_mul])
  unfold invoice
  rw [Nat.succ_mul (j+1),← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (reduction G U a b B r m).2 sum) (tc j)
end Directed.Potential
