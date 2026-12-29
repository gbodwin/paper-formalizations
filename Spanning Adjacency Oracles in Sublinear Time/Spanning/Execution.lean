import Spanning.Engine

/-! Execute the single-oracle process with row tables and a sparse decoder.
An ideal uniform tape is the remaining sampling primitive. The returned
counts separately charge tape positions and list cells plus trie visits. -/
namespace Spanning.Sampling.Machine
open Finset State
variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {m : Machine n} {b : ℕ}

structure Outcome (n : ℕ) where
  code : DecoderState n
  draws : ℕ
  updates : ℕ

def transition (m : Machine n) (I : Input n) (o : Order n) (b : ℕ) :
    Option (Edge n) → Machine n × ℕ
| none => (m.reindex I o b,2*n)
| some e => m.step I b e

def potential (s : State (Vertex n)) (b L fuel : ℕ) :=
  (L-b)*(6*n) + 4*(vertices s b).card + fuel*(height n+1)

theorem Valid.progress (v : Valid m I s b) (o : Order n) {L : ℕ} (lt : b < L)
    (fuel : ℕ) (z : RunState (Vertex n)) (cur : z.cur = s) (ix : z.b = b)
    {choice : Option (Edge n)} (legal : ∀ e, choice = some e → e ∈ successes I.graph s b) :
    let u := take z choice
    let x := transition m I o b choice
    Valid x.1 I u.cur u.b ∧
      x.2 + potential u.cur u.b L fuel ≤ potential s b L (fuel+1) := by
  subst s b
  cases choice with
  | none =>
    refine ⟨v.rebuild o,?_⟩
    have size : (vertices z.cur (z.b+1)).card ≤ n := by
      simpa [Vertex] using card_le_univ (vertices z.cur (z.b+1))
    simp only [transition,take,advance,potential]
    rw [show L-z.b=L-(z.b+1)+1 by omega,Nat.succ_mul (L-(z.b+1)),Nat.succ_mul fuel]
    omega
  | some e =>
    have h := legal e rfl
    obtain ⟨ok,c⟩ := v.step_ok h
    have drop := card_sdiff_add_card_eq_card (subset_before z.cur z.b e)
    refine ⟨ok,?_⟩
    simp only [transition,take,change,potential]
    rw [update h,Nat.succ_mul fuel]
    omega

/-- Abstract tape membership test. The filter is specified extensionally.
Only a predicate call on the actual sample is needed. -/
def tests (I : Input n) (m : Machine n) (b : ℕ) :=
  I.graph.filter fun e => useful m.store.table m.store.names b e = true

theorem Valid.test_eq (v : Valid m I s b) : tests I m b = successes I.graph s b := by
  ext e
  by_cases hg : e ∈ I.graph
  · rw [tests,mem_filter,v.data.test hg]
    simp [hg]
  · simp [tests,successes,hg]

def execute (I : Input n) (o : Order n) (L R j : ℕ) :
    ℕ → RunState (Vertex n) → Machine n → ℕ → ℕ → Dice (Outcome n)
| 0, _, m, d, u => .done ⟨m.oracle,d,u⟩
| fuel+1, z, m, d, u =>
  if z.b < L then
    let E := tapes (pool I.graph z.cur z.b) (lengthAt R j z.b)
    if h : E.Nonempty then
      .roll E h fun w =>
        let choice := first (tests I m z.b) w
        let x := transition m I o z.b choice
        execute I o L R j fuel (take z choice) x.1 (d+lengthAt R j z.b) (u+x.2)
    else execute I o L R j fuel (advance z) (m.reindex I o z.b) d (u+2*n)
  else .done ⟨m.oracle,d,u⟩

structure Simulates (I : Input n) (D U : ℕ) (z : RunState (Vertex n)) (x : Outcome n) : Prop where
  oracle : x.code.Valid z.cur
  draws : x.draws ≤ D
  updates : x.updates ≤ U

end Spanning.Sampling.Machine
