import Spanning.ScreenTrace
import Spanning.ScreenFive

namespace Spanning.Stage
open Multi Scan GeneralRead
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {D s b r : K}

noncomputable def traced (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    Memory.CPU.Task (Option (Code n)) :=
  let t := Screen.price n (Screen.batch n T)
  if ((Screen.plan x.1).run I).1 then
    let q := loop I hn .five 1 x.2
    ⟨q.val,t+q.steps⟩
  else ⟨none,t⟩

omit [IsStrictOrderedRing K] in
theorem traced_eq (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    traced I hn T x = choose I hn T x := by
  simp only [traced,choose,Screen.realize]

omit [IsStrictOrderedRing K] in
theorem prefix_charge (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    let p := Screen.plan x.1
    let i := (Nat.clog 2 n + Nat.clog 2 n)*(Screen.batch n T*4)*Screen.reps n
    Fintype.card (Screen.Tape n T) = 2^i ∧
    (p.run I).2 + i + (if (p.run I).1 then (loop I hn .five 1 x.2).steps else 0)
      ≤ (traced I hn T x).steps := by
  refine ⟨Screen.fair_sample ..,?_⟩
  have a := Screen.charged I x.1
  unfold traced
  dsimp only
  split
  · exact Nat.add_le_add_right a _
  · exact Nat.add_le_add_right a 0 |>.trans_eq (add_zero _)

theorem traced_result (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < r) (ru : r ≤ 1)
    (nr : 1 ≤ (n:K)*r) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let u := min (D/δ) s
    let T := max b (1/r)
    ∃ i j : ℕ, Fintype.card (Screen.Tape n T) = 2^i ∧ Fintype.card (Second I) = 2^j ∧
      rare (n^91) (fun x : RandomPair I T =>
        (spent I T x i j:K) ≤ budget n u r ∧
        Outcome .five I (budget n u r) (sizeFive n δ r) (traced I hn T x)) := by
  simp only [traced_eq]
  exact screened I hn sp root avg rp ru nr bp be

end Spanning.Stage
