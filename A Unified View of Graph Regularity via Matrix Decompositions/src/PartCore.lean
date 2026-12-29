import PartLaunch
import PartTotals
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
variable {F : Solver}
open Select (precision)
abbrev Output := ℕ × ℕ × Store × Option (Rows × Store)
def core (F : Solver) : Box Deck Output where
  S := Compact.PairState (Input F.S)
  start x := Compact.pair (Input F.S) x.1 x.2.1 x.2.2.1 x.2.2.2
  step := Compact.next (beginWith F.S) (move F)
  out
    | .run (.run (.done n c m a)) => some (n,c,m,a)
    | _ => none
def price (n b s D U : ℕ) := Compact.charge n (n+2) (Select.precision n b D) + totalTime n b s D U
def out (b : ℕ) (A : QMat n) (d : Fin n → ℕ) (p : Option (Pair n)) : Output :=
  let w := Select.precision n b (W d)
  (n,(W d)^2*n^2,Pack.mem A d w,p.map fun C => (Level.encode C,record w (Rank.score A d C)))
theorem coreT (h : LP.Input A b) (hn : ∀ p, 0 ≤ A p)
    (hf : Accept F L A d (Select.precision n b (W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let w := Select.precision n b (W d)
    (core F).Runs (price n b s (W d) U)
      (n,w,Compact.pack (Compact.prices d),Compact.pack (Compact.matrix A))
      (out b A d (PositiveSelector.select (LP.adapter (asLP L)) A d)) := by
  intro w
  let K := Expr.width (Rank.ops n) (b+W d)
  have l : b+W d ≤ K := Nat.le_add_left _ _
  have g : ∀ x ∈ Compact.prices d, Fits w (rep x) := by
    apply Compact.fit01 (w:=K)
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have v : d i ≤ W d := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact fits_bits (WL.natBit (v.trans ((Nat.le_add_left _ _).trans l)))
  have u := Compact.prepare (beginWith F.S) (move F) (Compact.prices d) A g
    (Compact.matrix_fit A (b:=b) h ((Nat.le_add_right _ _).trans l))
  rw [show (Compact.prices d).length=n+2 by simp [Compact.prices,Addr.row]] at u
  have v := machine h hn hf hs
  have p := (Within.fromRun v).lift (g:=Compact.next (beginWith F.S) (move F))
    Compact.PairState.run (by intro i t e;simp only [Compact.next,e,Option.map_some])
  exact ⟨_,u.trans p,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Partition.Linear
