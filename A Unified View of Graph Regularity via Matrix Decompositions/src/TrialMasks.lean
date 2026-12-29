import TrialPair
import TrialOnes
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def stripe : Box (Box.Pair (ℕ × Grid)) (Box.Pair (ℕ × Grid)) :=
  cell.sweep.route (fun (i,k,n,g) => ((n,i,k,g),())) (fun (n,i,k,g) _ => (i,k,n,g))
def stripeCost (n : ℕ) := Box.repeatTime n (Box.repeatTime n (cellTime n))
theorem stripeT (n : ℕ) :
    stripe.sweep.Runs (stripeCost n) (n,n,[]) (n,n,(List.finRange n).reverse.flatMap lineCode) := by
  have a := Box.sweepT (P:=stripe) (n:=n) (t:=Box.repeatTime n (cellTime n))
    (fun k => (n,emitted lineCode k [])) (by
      intro i
      rw [emittedSucc]
      unfold stripe
      apply Box.wiring _ _ _ () (emitRow i (emitted lineCode i.val [])) <;> rfl)
  simpa only [emitted,List.take_zero,List.reverse_nil,List.flatMap_nil,List.append_nil,
    List.take_of_length_le (show (List.finRange n).length ≤ n by simp)] using! a
theorem masksEq (A : MatrixQ n) :
    masks (entries A).t = (List.finRange n).reverse.flatMap lineCode := by
  change hist reply (entryMask ∘ (finProdFinEquiv (m:=n) (n:=n)).symm) = _
  rw [histEq,←List.map_map,pairsEq,pairs,List.map_flatMap,List.reverse_flatMap,List.flatMap_assoc]
  simp only [Function.comp_apply,←List.map_reverse,List.flatMap_map]
  rfl
def drainN : Box ℕ Unit where
  S := ℕ
  start := id
  step
    | 0 => none
    | k+1 => some k
  out _ := some ()
theorem drainNT (n : ℕ) : drainN.Runs n n () := by
  suffices h : Within drainN.step n n (0 : ℕ) from ⟨_,h,rfl,rfl⟩
  induction n with
  | zero => exact .exactT (.refl _)
  | succ n ih => exact .cons rfl ih
def maskAll : Box ℕ (ℕ × Grid) :=
  double.route (fun n => (n,())) (fun (i,j) _ => (i,j,[])) ▷▷
    stripe.sweep ▷▷ drainN.route (fun (i,j,g) => (i,(j,g))) (fun _ x => x)
def allCost (n : ℕ) := Box.join (addCost n) (Box.join (stripeCost n) n)
theorem maskAllT (A : MatrixQ n) :
    maskAll.Runs (allCost n) n (n,masks (entries A).t) := by
  rw [masksEq]
  unfold maskAll
  refine Box.Runs.seqT ?_ ((stripeT n).seqT ?_)
  · apply Box.wiring _ _ _ () (doubleT n) <;> rfl
  · apply Box.wiring _ _ _ (n,(List.finRange n).reverse.flatMap lineCode) (drainNT n) <;> rfl
end GraphRegularity.Gate.Trial
