import Ram.Arena
namespace Directed.Ram
open Serial Difference Maker
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {m : ℕ} {L : ℝ}

def withSetup (K C : ℕ) (t : List Bool) :=
  let n := Fintype.card V
  let s := zeroFill (regions n C).sum
  let p := result G K C t
  (p.1,s.2+p.2)
def budget (n C : ℕ) := 1+5*(base n+(C+1)*slope n)

theorem end_to_end (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (C : ℕ) :
    let n := Fintype.card V
    let z := withSetup G ⌈L⌉₊ C
    let b := lengthBound n C
    let mem := (regions n C).sum
    b ≤ tapeBound n C ∧
    arena (ceiling n C) (regions n C) 0 = some mem ∧ mem < 2^bits n C ∧
    (∀ t, (z t).1 = deliver G ⌈L⌉₊ C t ∧ Program.Transversal G L (z t).1 ∧
      (t.length = b → (z t).2 ≤ budget n C)) ∧
    Fair.Code.fair b (fun t => if tooLarge n m L (z t).1 then 1 else 0) ≤ 1/(n:ℝ)^C := by
  intro n z b mem
  obtain ⟨r,h,q⟩ := Ram.certified G hn hl hu he C
  obtain ⟨a,_,c,p⟩ := allocate (show 0 < n by unfold n; omega) C
  refine ⟨r,a,p,fun t => ⟨(h t).1,(h t).2.1,fun e => ?_⟩,q⟩
  apply (Nat.add_le_add c ((h t).2.2 e)).trans_eq
  unfold budget
  rw [← expanded]
  ring
end Directed.Ram
