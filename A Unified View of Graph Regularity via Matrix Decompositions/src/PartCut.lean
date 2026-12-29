import PartSigns
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace AN
open RefineRun
def best (D : MatrixQ n) (x y : Pair n) :=
  if (readCut D x).1 ≤ (readCut D y).1 then y else x
def pick (D : MatrixQ n) (c : Pair n) :=
  let e a := best D (quadrant c a false) (quadrant c a true)
  best D (e false) (e true)
theorem both (D : MatrixQ n) (x y : Pair n) :
    (readCut D x).1 ≤ (readCut D (best D x y)).1 ∧
    (readCut D y).1 ≤ (readCut D (best D x y)).1 := by
  unfold best
  split <;> exact ⟨by linarith,by linarith⟩
theorem upper (D : MatrixQ n) (c : Pair n) :
    form (lift D) c ≤ 4 * |rect (lift D) (pick D c)| := by
  let e a := best D (quadrant c a false) (quadrant c a true)
  have h (a b : Bool) :
      (readCut D (quadrant c a b)).1 ≤ (readCut D (pick D c)).1 := by
    refine le_trans (b:=(readCut D (e a)).1) ?_ ?_
    · cases b
      · exact (both _ _ _).1
      · exact (both _ _ _).2
    · cases a
      · exact (both D (e false) (e true)).1
      · exact (both D (e false) (e true)).2
  have v (a b : Bool) := Rat.cast_le (K:=ℝ) |>.mpr (h a b)
  simp only [read_eq] at v
  rw [expand]
  linarith only [(abs_le.mp (v true true)).2,(abs_le.mp (v true false)).1,
    (abs_le.mp (v false true)).1,(abs_le.mp (v false false)).2]
def AN03 (f : OracleQ n) :=
  ∀ D : MatrixQ n, ∃ B : ℝ, (∀ c, |form (lift D) c| ≤ B) ∧ 3 * B ≤ 100 * form (lift D) (f D)
theorem contract {f : OracleQ n} (ok : AN03 f) :
    CutGuarantee (fun D => pick D (f D)) 200 := by
  intro D c
  obtain ⟨B,h,a⟩ := ok D
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_natCast,read_eq,read_eq]
  norm_num
  linarith only [lower _ c h,a,upper D (f D),abs_nonneg (rect (lift D) (pick D (f D)))]
theorem slack {B x : ℝ} (pos : 1 ≤ B) (hx : B/27-(1/100)/9 ≤ x) :
    3*B ≤ 100*x := by linarith
end AN
end GraphRegularity.Gate.Trial.Partition
