import PartBranch
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Branch
open Calib Occ.Word
open Occ.Stack (encodePart)
variable [NeZero n]
def budget (n b U : ℕ) := n+(n+1+1)+(Weak.totalTime n (Calib.bits n b) 0 n+n*U+1)+1
def expected (α : Type) (q : OracleQ n) (U b : ℕ) (A : MatrixQ n) (C ε : ℚ) : Calib.Route.State α :=
  let w := Calib.width n b
  let d := record w 0
  let a := encodePart (Occ.first (Fin n))
  let t := tableE b ε
  let m := memory w (seed A (delta A C ε))
  let k := Count.limit n ε
  if 0 < k ∧ 0 < η A C ε then
    if k < n then
      let r := Occ.run (RR.config q U false A (delta A C ε)) k
      .active t (.done n (memory w (weighted A (delta A C ε)))
        (encodePart r.current) (encodePart r.best) (record w r.score))
    else .singletons n t m a a d
  else .trivial n k t m a a d

theorem machine (ho : Weak.Interface o q (Calib.bits n b) U) (h : WL.Sized b A)
    (hc : Cost.Bits b (C:ℝ)) (he : Cost.Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let a := encodePart (Occ.first (Fin n))
    Within (step o) (budget n b U)
      (.decideAt n (Count.limit n ε) (tableE b ε) (memory w (seed A (delta A C ε)))
        a a (record w 0) (decide (η A C ε ≤ 0))) (.emit (.run (expected α q U b A C ε))) := by
  intro w a
  let k := Count.limit n ε
  let m := memory w (seed A (delta A C ε))
  let t := tableE b ε
  let d := record w 0
  have le : k ≤ n := min_le_left _ _

  by_cases ok : 0 < k ∧ 0 < η A C ε
  · have f : step o (.decideAt n k t m a a d (decide (η A C ε ≤ 0))) =
        some (.splitAt n k 0 t m a a d) := by
      simp [step,not_le.mpr ok.2,ne_of_gt ok.1]
    refine .cons f ?_
    unfold expected
    dsimp only
    rw [ite_eq_left ok]
    by_cases hk : k < n
    · rw [ite_eq_left hk]
      have u := Weak.machine ho (h.mono (larger n b)) (Calib.small h hc he) k
      dsimp only at u
      rw [WL.Bill.exactOut] at u
      have g := (Within.fromRun u).lift (g:=step o) (.active t)
        (by intro x y v; simp only [step,v])
      refine ((enter o t m a a d hk).trans (g.trans (.one rfl))).mono ?_
      unfold Weak.totalTime
      gcongr
    · rw [ite_eq_right hk]
      have e : k = n := by omega
      have g := scan o t m a a d 0 le
      rw [e,Nat.sub_self] at g
      change Within (step o) _ (.splitAt n k 0 t m a a d) (.emit (.run (.singletons n t m a a d)))
      rw [e]
      exact (g.trans (.one rfl)).mono (by omega)
  · have f : step o (.decideAt n k t m a a d (decide (η A C ε ≤ 0))) =
        some (.emit (.run (.trivial n k t m a a d))) := by
      by_cases u : k = 0
      · simp [step,u]
      · have v := le_of_not_gt (fun p => ok ⟨Nat.pos_of_ne_zero u,p⟩)
        simp [step,v]
    unfold expected
    dsimp only
    rw [ite_eq_right ok]
    exact (Within.one f).mono (Nat.le_add_left _ _)

end Branch
end GraphRegularity.Gate.Trial.Partition
