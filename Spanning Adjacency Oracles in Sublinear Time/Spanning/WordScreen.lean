import Spanning.WordVisit
import Spanning.ScreenPrefix

/-! The subunit general five-spanner screen. Eagerly folding within
each row gives the same vote as the short-circuit probe plan. -/
namespace Spanning.Screen
open Memory.CPU Stage.Word Finset
variable {n k d L : ℕ}

/-- Read the two padded coordinates from the uniform tape. The exact
two log-widths are charged, followed by the two validity tags and
at most one matrix probe. Padding never issues an invalid query. -/
def lookupPair (I : Input n) (x : Pair n) : Memory.CPU.Task Bool := do
  let a ← (⟨x.1,Nat.clog 2 n⟩ : Memory.CPU.Task (Pad n))
  let b ← (⟨x.2,Nat.clog 2 n⟩ : Memory.CPU.Task (Pad n))
  jump
  jump
  (⟨((one (a,b)).run I).1,1⟩ : Memory.CPU.Task Bool)

def pairCost (n : ℕ) := Nat.clog 2 n+Nat.clog 2 n+7

def sweep (I : Input n) : {k : ℕ} → (Fin k → Pair n) → Memory.CPU.Task Bool
  | 0, _ => pure false
  | k+1, x => do
    let b ← lookupPair I (x 0)
    let c ← sweep I (fun i : Fin k => x i.succ)
    iterate
    either b c

theorem sweep_spec (I : Input n) (x : Fin k → Pair n) :
    ((sweep I x).val = true ↔ ∃ j, probe I (x j) = true) ∧
    (sweep I x).steps = k*pairCost n := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun i : Fin k => x i.succ)
    simp only [sweep,seq_val,seq_steps,either,iterate,
      lookupPair,jump,one_run,Bool.or_eq_true,a,b,Fin.exists_fin_succ]
    exact ⟨trivial,by unfold pairCost; ring⟩

def countVotes (I : Input n) : {L : ℕ} → Sample n d L → Memory.CPU.Task ℕ
  | 0, _ => pure 0
  | L+1,x => do
    let y ← sweep I (x 0)
    let a ← countVotes I (fun i : Fin L => x i.succ)
    iterate
    add y.toNat a

theorem votes_spec (I : Input n) (x : Sample n d L) :
    (countVotes I x).val = ∑ i, (liveTrial I (x i)).toNat ∧
    (countVotes I x).steps = (d*4*pairCost n+4)*L := by
  induction L with
  | zero => simp [countVotes]
  | succ L ih =>
    obtain ⟨a,b⟩ := ih (fun i : Fin L => x i.succ)
    have e : (sweep I (x 0)).val = liveTrial I (x 0) := by
      rw [Bool.eq_iff_iff,liveTrial,decide_eq_true_eq]
      exact (sweep_spec ..).1
    simp only [countVotes,seq_val,seq_steps,iterate,add,e,(sweep_spec ..).2,a,b,
      Fin.sum_univ_succ]
    exact ⟨trivial,by ring⟩

def vote (I : Input n) (x : Sample n d L) : Memory.CPU.Task Bool := do
  let k ← countVotes I x
  let y ← add k k
  let a ← lt y L
  jump
  test (!a)

theorem vote_spec (I : Input n) (x : Sample n d (reps n)) (dp : 0 < d) :
    (vote I x).val = run I x ∧ (vote I x).steps ≤ price n d := by
  obtain ⟨a,b⟩ := votes_spec I x
  constructor
  · rw [← realize,plan,transform_run,tally_run]
    simp only [vote,seq_val,add,lt,test,a,← two_mul]
    rw [Bool.eq_iff_iff]
    simp
  · simp only [vote,seq_steps,add,lt,jump,test,b,price,pairCost]
    have h : 4 ≤ d*8 := by omega
    linarith only [Nat.mul_le_mul_right (reps n) h, Nat.zero_le (d*reps n)]

end Spanning.Screen

namespace Spanning.Stage.Word
open Multi Scan Memory.CPU GeneralRead
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {D s b r T : K}

noncomputable def gated (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    Memory.CPU.Task (Option (Code n)) := do
  let yes ← Screen.vote I x.1
  if yes then visit I hn .five 1 x.2 Finset.univ.toList else pure none

omit [IsStrictOrderedRing K] in
theorem gated_eq (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T)
    (dp : 0 < Screen.batch n T) :
    (gated I hn T x).val = (choose I hn T x).val ∧
    (gated I hn T x).steps ≤ (choose I hn T x).steps := by
  obtain ⟨a,c⟩ := Screen.vote_spec I x.1 dp
  obtain ⟨e,f⟩ := visit_exact I hn .five 1 x.2
  simp only [gated,choose,seq_val,seq_steps,a]
  split
  · exact ⟨e,Nat.add_le_add c f⟩
  · exact ⟨rfl,(Nat.add_zero _).le.trans c⟩

/-- Joint success with the original failure bound, original conditional
bit budget and original scalar bound, now using the measured prefix. -/
theorem gated_result (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < r) (ru : r ≤ 1)
    (nr : 1 ≤ (n:K)*r) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let u := min (D/δ) s
    let T := max b (1/r)
    ∃ i j : ℕ, Fintype.card (Screen.Tape n T) = 2^i ∧ Fintype.card (Second I) = 2^j ∧
      rare (n^91) (fun x : RandomPair I T =>
        (spent I T x i j:K) ≤ budget n u r ∧
        Outcome .five I (budget n u r) (sizeFive n δ r) (gated I hn T x)) := by
  intro δ u T
  have tp : 0 < T := (zero_lt_one.trans_le bp).trans_le (le_max_left ..)
  have np : (0:K) < n := Nat.cast_pos.mpr (by omega)
  have dp : 0 < Screen.batch n T := Nat.ceil_pos.mpr (div_pos (by positivity) tp)
  obtain ⟨i,j,a,c,v⟩ := screened I hn sp root avg rp ru nr bp be
  refine ⟨i,j,a,c,v.weaken ?_⟩
  intro x ok
  obtain ⟨e,f⟩ := gated_eq I hn T x dp
  refine ⟨ok.1,(Nat.cast_le.mpr f).trans ok.2.1,?_⟩
  rw [e]
  exact ok.2.2

end Spanning.Stage.Word
