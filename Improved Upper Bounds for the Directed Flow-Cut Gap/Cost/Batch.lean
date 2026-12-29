import Cost.Loop
namespace Directed.Serial
open Maker Adaptive Difference Finset Ties Online Witness Fair
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K m : ℕ} {L : ℝ}

def batch (K : ℕ) : ℕ → List (Finset V) → Runner (List (Finset V))
 | 0,_ => done []
 | k+1,past => Online.chain (trial G past K) fun x =>
    Online.chain (batch K k (x::past)) fun xs => done (x::xs)

theorem batch_spec (hk : 0 < K) (kn : K ≤ Fintype.card V) (k : ℕ) (past : List (Finset V)) :
    let n := Fintype.card V
    Refines (rate n) (k*(n^2*stageFee n)) (batch G K k past)
      (Ties.series G (Difference.policy G) K k past) := by
  intro n
  induction k generalizing past with
  | zero => exact finish [] _ _
  | succ k ih =>
    rw [batch,Ties.series,Nat.succ_mul,add_comm (k*(n^2*stageFee n))]
    apply (trial_spec G past hk kn).thenDo
    intro x
    exact (ih (x::past)).thenDo (r:=0) fun xs => finish _ _ _

def boundedRun (K C : ℕ) :=
  Online.chain (batch G K (rounds (Fintype.card V)*(C+1)) []) fun xs => done (answer xs)

def out (K C : ℕ) (t : Tape) :=
  let z := boundedRun G K C t
  ((z.2.map Prod.fst).getD univ,z.1)

def bill (n C b : ℕ) := rounds n * (C+1) * (n^2*stageFee n) + rate n * b

theorem agree (hk : 0 < K) (kn : K ≤ Fintype.card V) (C : ℕ) (t : Tape) :
    (out G K C t).1 = deliver G K C t ∧
      (out G K C t).2 ≤ bill (Fintype.card V) C t.length := by
  let n := Fintype.card V
  have h : Refines (rate n) (rounds n*(C+1)*(n^2*stageFee n))
      (boundedRun G K C) (online G (Difference.policy G) K (C+1)) :=
    (batch_spec G hk kn _ []).thenDo (r:=0) (fun _ => finish _ _ _)
  constructor
  · simp only [out,deliver,result,h.eq]
  exact (Nat.le_add_right ..).trans (h.money t)

theorem measured (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (C : ℕ) :
    let n := Fintype.card V
    let z := out G ⌈L⌉₊ C
    let b := lengthBound n C
    (∀ t, Program.Transversal G L (z t).1 ∧ (z t).2 ≤ bill n C t.length) ∧
    Code.fair b (fun t => if tooLarge n m L (z t).1 then 1 else 0) ≤ 1/(n:ℝ)^C := by
  intro n z b
  have k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hl)
  have same := agree G k (Nat.ceil_le.mpr hu) C
  obtain ⟨v,q⟩ := deadline G hn hl hu he C
  refine ⟨fun t => ⟨?_,(same t).2⟩,?_⟩
  · rw [show (z t).1 = _ from (same t).1]
    exact v _
  simpa only [z,fun t => (same t).1] using! (show
      Code.fair b (fun t => if tooLarge n m L (deliver G ⌈L⌉₊ C t) then 1 else 0) ≤ 1/(n:ℝ)^C from q)
end Directed.Serial
