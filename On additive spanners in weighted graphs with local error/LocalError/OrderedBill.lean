import LocalError.RestrictedWork

namespace LocalError.Finish
open SimpleGraph Ordered DP Finset TwoDP
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V}

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (first : List V) (later : List (Edges V × V)) :=
  let h := Fintype.card V-1
  let a := total first fun t =>
    (TwoDP.sweep vs (fun _ => Pairwise.key w : (v : V) → G.Walk v t → _) h).bill
  let b := total later fun r => (restricted G vs w r.1 r.2 h).bill
  a.plus b

/-- All traces are allowed here, including adaptively chosen restrictions. -/
theorem bill_spec (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (first : List V) (later : List (Edges V × V)) :
    let n := Fintype.card V
    Bill.ok (n-1) ((first.length+later.length)*DP.scans n 0) (bill N.G vs w first later) := by
  have hl : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
  dsimp only [bill]
  rw [Nat.add_mul]
  apply Bill.merge
  · apply total_ok
    intro t _
    simpa only [hl,DP.scans,Nat.zero_add,Nat.mul_one] using
      (sweep_work hv (fun _ => Pairwise.key w : (v : V) → N.G.Walk v t → _) (Fintype.card V-1)).2
  · apply total_ok
    intro r _
    simpa only [hl,DP.scans,Nat.zero_add,Nat.mul_one] using
      (restricted_work (N := N) hv w r.1 r.2 (Fintype.card V-1))

/-- Padded dense scans, path operand positions and job lookups. -/
def schedule (n p e : ℕ) (o : Report V) :=
  let q := o.output
  (e+1)*(e+1) + 2*(p+1) + o.probes +
  (q.visits+1)*(n*n) + (2*q.select+q.visits+p)*(p+1) +
  (p+q.visits)*n*(n+1) + q.slots*(1+n+2*n) +
  (p+q.visits)*(n+1) + (1+p+q.adds)*(n*n)

/-- Polynomial in vertex, demand and input edge counts. -/
def allowance (n p e : ℕ) :=
  (e+1)*(e+1) + 2*(p+1) + n*(n+2*p*n) +
  (p+1)*(n*n) + (p*(p+1)+p+p)*(p+1) +
  (p+p)*n*(n+1) + (2*p*(n*(n*n)))*(1+n+2*n) +
  (p+p)*(n+1) + (1+p+p)*(n*n)

omit [DecidableEq V] [Fintype V] in
theorem budget {n p : ℕ} (e : ℕ) {o : Report V}
    (hc : Counters n p o.output) (hs : o.probes ≤ n*(n+2*p*n)) :
    schedule n p e o ≤ allowance n p e := by
  obtain ⟨hv,ha,hl,hb⟩ := hc
  simp only [schedule,allowance,hv,hl,hb,DP.scans,Nat.zero_add,Nat.mul_one]
  gcongr
  exact Nat.sub_le _ _

end LocalError.Finish
