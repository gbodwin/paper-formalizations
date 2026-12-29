import Directed.RouteTags
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Height Poly
variable (G U a b B) (p : Plan V) {S : Solver} {w : Work} {c d k : ℕ}

def priceLimit (c d n k : ℕ) :=
  c * (capacity (n+1) (maximum n) (hintBits n k (base c d n k))+1)^d

def checks (S : Solver) (w : Work) :=
  ((shrink G U a b B S p).2.map fun T => w (ask G U a b B T (price p.1))).sum

theorem check_cost (r : Polynomial S w c d) (o : Writes S w) (m : Small k (4*B))
    (q : request G U a b B S = some p) :
    let n := Fintype.card V
    checks G U a b B p S w ≤ maximum n * priceLimit c d n k := by
  intro n
  obtain ⟨v,h⟩ := priced_call G U a b B p r o m q
  obtain ⟨_,_,sz,le⟩ := shrunk G U a b B r.correct v
  have y (i) : Small (base c d n k) (price p.1 i) := (input _).mono (h i)
  suffices est : ∀ L : List (Finset (Key V)), (∀ T ∈ L, T.card ≤ maximum n) →
      (L.map fun T => w (ask G U a b B T (price p.1))).sum ≤ L.length*priceLimit c d n k from
    (est _ le).trans (Nat.mul_le_mul_right _ sz)
  intro L
  induction L with
  | nil => simp
  | cons T t ih =>
    intro a'
    obtain ⟨lt,z⟩ := List.forall_mem_cons.mp a'
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add (ih z)
    apply (r.call (ask_short G U a b B T m y)).2.trans
    unfold priceLimit capacity
    rw [Fintype.card_coe]
    gcongr

def convert (S : Solver) (r : Reliable S) (h : Valid G U a b B p) :=
  oraclePacket G U a b B (hints G U a b B S p) p S r h

theorem certificate (r : Polynomial S w c d) (o : Writes S w) (m : Small k (4*B))
    (q : request G U a b B S = some p) :
    let n := Fintype.card V
    let h := (priced_call G U a b B p r o m q).1
    let l := hints G U a b B S p
    let j := firstHit G U a b B l p S r.correct h
    let y := solution G U a b B l p S r.correct h
    Accepted G U a b B p (convert G U a b B p S r.correct h) ∧
    extent p y ≤ max (base c d n k) (unit c d n k) ∧
    j = 0 ∧ checks G U a b B p S w + invoice G U a b B l p w j ≤
      maximum n * priceLimit c d n k + (base c d n k + 2*unit c d n k) := by
  intro n h l j y
  obtain ⟨a',e,_,t⟩ := meter G U a b B l p r o m q
  have z : j = 0 := (immediate G U a b B r.correct h).2
  refine ⟨a',e,z,Nat.add_le_add (check_cost G U a b B p r o m q) ?_⟩
  exact t.trans_eq (by rw [show firstHit G U a b B l p S r.correct h = 0 from z])
end Directed.Routes
