import Restoration.Decompose

namespace Restoration
namespace Search
open scoped Classical
noncomputable section

/-- Instrument the binary search with the midpoint queries, including
repeated successful probes when the bracket is already tight. -/
def measured (P : ℕ → Prop) (lo hi : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (lo,[])
  | fuel+1 =>
    let mid := (lo+hi)/2
    let z := if P mid then measured P mid hi fuel else measured P lo mid fuel
    (z.1, mid :: z.2)

theorem measured_spec (P : ℕ → Prop) (lo hi fuel : ℕ) :
    (measured P lo hi fuel).1 = bisect P lo hi fuel ∧
    (measured P lo hi fuel).2.length = fuel := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [measured, bisect]
    dsimp only
    split <;> simp only [List.length_cons, (ih _ _).1, (ih _ _).2, and_self]

/-- The second list records the actual interval tests, followed in each
round by one call to recover the deletion witness for the returned piece. -/
def traceRun (P : ℕ → ℕ → Prop) (n skip x : ℕ) :
    ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => ([],[])
  | fuel+1 =>
    let z := measured (fun j => j ≤ n ∧ P x j) x (n+1) (n.log2+1)
    let rest := if z.1 < n then traceRun P n skip (z.1+skip) fuel else ([],[])
    ((x,z.1) :: rest.1, z.2.map (fun j => (x,j)) ++ (x,z.1) :: rest.2)

theorem trace_spec (P : ℕ → ℕ → Prop) (n skip x fuel : ℕ) :
    let z := traceRun P n skip x fuel
    z.1 = run P n skip x fuel ∧ z.2.length = z.1.length * (n.log2+2) := by
  induction fuel generalizing x with
  | zero => simp [traceRun,run]
  | succ f ih =>
    have hy := measured_spec (fun j => j ≤ n ∧ P x j) x (n+1) (n.log2+1)
    have eq : (measured (fun j => j ≤ n ∧ P x j) x (n+1) (n.log2+1)).1 =
        endpoint P n x := hy.1
    rw [traceRun,run]
    simp only [eq, List.length_append, List.length_map, List.length_cons, hy.2]
    split
    · next pos =>
      obtain ⟨a,b⟩ := ih (endpoint P n x+skip)
      constructor
      · exact congrArg (List.cons (x,endpoint P n x)) a
      · rw [Nat.add_mul, Nat.one_mul]
        omega
    · simp

variable {V E : Type} [DecidableEq E] {G : Graph V E} {p : Path G}
variable {F : Finset E} {k skip : ℕ}
variable (solver : Matcher E) (H : Distances G F) (K : Distances G ∅)

theorem loop_budget (D : Finset E) (L R : E → Finset E) (fuel : ℕ) :
    (reduceLoop solver L R D fuel).2 ≤ fuel := by
  induction fuel generalizing D with
  | zero => exact le_rfl
  | succ n ih =>
    rw [reduceLoop]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

def cost (p : Path G) (P : Prices) (z : ℕ × ℕ) :=
  charged P F (Path.result solver H K p z.1 z.2).2

theorem total_charge (p : Path G) (P : Prices) (L : List (ℕ × ℕ)) :
    (L.map (cost solver H K p P)).sum ≤ L.length * envelope P F.card := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm _ (envelope _ _)]
    apply Nat.add_le_add _ ih
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right P.distance (query_bound F))) le_rfl)
      (Nat.mul_le_mul_right _ (loop_budget solver _ _ _ _))

/-- The actual query trace has logarithmic cost per piece and polynomial
total cost in the vertex count and number of failures, for polynomial
prices of the named external primitives. -/
theorem runtime [Fintype V] (v : p.Valid F 0 p.n) (simple : p.Simple) (hk : 0 < k)
    (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G) (P : Prices) :
    let z := traceRun (Path.accepts solver H K p (F.card/k)) p.n skip 0 (p.n+1)
    let out := records solver H K p k skip
    out = z.1.map (fun e => (e.1,e.2,(Path.result solver H K p e.1 e.2).1)) ∧
    z.2.length = out.length * (p.n.log2+2) ∧
    (z.2.map (cost solver H K p P)).sum ≤
      Fintype.card V * (Fintype.card V+1) * envelope P F.card := by
  let A := Path.accepts solver H K p (F.card/k)
  let z := traceRun A p.n skip 0 (p.n+1)
  have spec := trace_spec A p.n skip 0 (p.n+1)
  have eq : records solver H K p k skip =
      z.1.map (fun e => (e.1,e.2,(Path.result solver H K p e.1 e.2).1)) :=
    congrArg (List.map _) spec.1.symm
  have le : (records solver H K p k skip).length * (p.n.log2+2) ≤
      (p.n+1)*(p.n+2) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := theorem26 solver H K v hk hs unit
    exact h
  have count : z.2.length = (records solver H K p k skip).length * (p.n.log2+2) := by
    rw [eq, List.length_map]
    exact spec.2
  refine ⟨eq,count,(total_charge solver H K p P z.2).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [count]
  exact le.trans (Nat.mul_le_mul simple.size (Nat.succ_le_succ simple.size))

end
end Search
end Restoration
