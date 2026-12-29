import Ram.Winner
namespace Directed.Ram
open Maker Adaptive Difference Finset Ties Online Witness Fair Serial
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ}

def repeatTrials (K : ℕ) : ℕ → List (Finset V) → Runner (List (Finset V))
 | 0,_ => done []
 | k+1,past => Online.chain (attempt G past K) fun x =>
    Online.chain (repeatTrials K k (x::past)) fun xs => done (x::xs)

theorem size (K k : ℕ) (p : List (Finset V)) (t : Tape) (l : List (Finset V)) (u : Tape)
    (e : (repeatTrials G K k p t).2 = some (l,u)) : l.length = k := by
  induction k generalizing p t l u with
  | zero => simp [repeatTrials,done] at e; simp [← e.1]
  | succ k ih =>
    rw [repeatTrials,Online.chain] at e
    cases r : (attempt G p K t).2 with
    | none => simp [r] at e
    | some j =>
      simp only [r,Online.chain] at e
      cases q : (repeatTrials G K k (j.1::p) j.2).2 with
      | none => simp [q] at e
      | some z =>
        simp [q,done] at e
        rw [← e.1,List.length_cons,ih _ _ z.1 z.2 q]

theorem repeated (hk : 0 < K) (kn : K ≤ Fintype.card V) (k : ℕ) (past : List (Finset V)) :
    let n := Fintype.card V
    Refines (rate n) (k*trialFee n) (repeatTrials G K k past)
      (Ties.series G (Difference.policy G) K k past) := by
  intro n
  induction k generalizing past with
  | zero => exact finish [] _ _
  | succ k ih =>
    rw [repeatTrials,Ties.series,Nat.succ_mul,add_comm (k*trialFee n)]
    apply (attempt_spec G past hk kn).thenDo
    intro x
    exact (ih (x::past)).thenDo (r:=0) fun xs => finish _ _ _

def front (n k b : ℕ) :=
  80+sortFee n+sortFee (2*n+1)+squareFee n 6+14*n+28*k+9*b
def total (n k b : ℕ) := k*trialFee n+rate n*b+finalFee n k+front n k b
def result (K C : ℕ) (t : Tape) :=
  let n := Fintype.card V
  let k := Maker.rounds n*(C+1)
  let p := repeatTrials G K k [] t
  let f := front n k t.length
  match p.2 with
  | none => (univ,p.1+f)
  | some (l,_) => let a := choose l; (a.1,p.1+a.2+f)

theorem result_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) (C : ℕ) (t : Tape) :
    let n := Fintype.card V
    let k := Maker.rounds n*(C+1)
    (result G K C t).1 = deliver G K C t ∧
    (result G K C t).2 ≤ total n k t.length := by
  intro n k
  let p := repeatTrials G K k [] t
  have h := repeated G hk kn k []
  have x : p.1 ≤ k*trialFee n + rate n*t.length := (Nat.le_add_right ..).trans (h.money t)
  have m : (repeatTrials G K k [] t).2 = p.2 := rfl
  cases q : p.2 with
  | none =>
    have f := m.trans q
    constructor
    · simp only [result,deliver,Online.result,online,Online.chain,← h.eq,f,k,n] 
      rfl
    · dsimp only [result]; rw [f]
      exact Nat.add_le_add_right (x.trans (Nat.le_add_right ..)) _
  | some z =>
    rcases z with ⟨l,u⟩
    have f := m.trans q
    obtain ⟨a,b⟩ := choose_spec l
    rw [size G K k [] t l u f] at b
    constructor
    · simp only [result,deliver,Online.result,online,Online.chain,← h.eq,f,k,n,done,a]
      rfl
    · dsimp only [result]; rw [f]
      exact Nat.add_le_add_right (Nat.add_le_add x b) _
end Directed.Ram
