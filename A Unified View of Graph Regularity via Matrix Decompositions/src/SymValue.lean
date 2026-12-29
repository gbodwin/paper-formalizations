import SymWrite
import SymResidual
import CalibrationOrdered
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
open Algorithmic
variable {r : ℕ}
def val (D : Prefix n r) (p : Fin n × Fin n) (i : Fin r) :=
  (if inside (D.mask i) p then D.coef i/2 else 0) +
  (if inside (turned (D.mask i)) p then D.coef i/2 else 0)
theorem sumVal (D : Prefix n r) (l : List (Fin r)) (p : Fin n × Fin n) :
    accumulate D l p = (l.map (val D p)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [accumulate]
  | append_singleton l i ih =>
    rw [extend]
    simp [double,added,ih,val,add_assoc]
theorem pairedValue (D : Machine.Record n) :
    pack (result D.t) = Positive.sym (Machine.output D).F := by
  funext p
  rw [paired,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  change ((accumulate D.t (all D.len) p:ℚ):ℝ) = _
  rw [sumVal,all,List.map_reverse,List.sum_reverse]
  rw [← List.ofFn_eq_map,List.sum_ofFn,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [val,Algorithmic.copyCut,Algorithmic.half,Machine.output,pack,apply_ite Rat.cast,Rat.cast_add,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat,↓reduceIte,Bool.false_eq_true]
  rfl
def leftover (A : MatrixQ n) (D : Machine.Record n) := diff A D.weights (result D.t)
theorem leftoverValue (A : MatrixQ n) (D : Machine.Record n) :
    pack (leftover A D) = pack A - full (Machine.output D).e (Positive.sym (Machine.output D).F) := by
  rw [← pairedValue]
  funext p
  simp [leftover,diff,pack,full,Machine.output]
end GraphRegularity.Gate.Trial.Symmetric
