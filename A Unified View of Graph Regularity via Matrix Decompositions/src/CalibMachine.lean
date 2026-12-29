import CalibRoute
namespace GraphRegularity.Gate.Calib.Route
open Machine Addr Occ.Word
open Occ.Stack (encodePart)
variable {α : Type} {o : Weak.Port α} {n b U : ℕ} [NeZero n]
    {A : MatrixQ n} {C ε : ℚ} {q : OracleQ n}
def budget (n b U : ℕ) :=
  cost n b+(n+(n+1+1)+(Blocks.Loop.totalTime n (bits n b) 0 n + n*(n*n*U))+1+1)
def expected (α : Type) (q : OracleQ n) (U b : ℕ) (A : MatrixQ n) (C ε : ℚ) : State α :=
  let w := width n b
  let d := record w 0
  let a := encodePart (Occ.first (Fin n))
  let t := tableE b ε
  let m := memory w (seed A (delta A C ε))
  let k := limit n ε
  if 0 < k ∧ 0 < η A C ε then
    if k < n then
      let r := Occ.run (RR.config q U true A (delta A C ε)) k
      .active t (.done n (memory w (weighted A (delta A C ε)))
        (encodePart r.current) (encodePart r.best) (record w r.score))
    else .singletons n t m a a d
  else .trivial n k t m a a d
def start (α : Type) (n : ℕ) (a : Grid) (d m t : Store) (a' : Grid) : State α :=
  .prep a a' d (.copy n 0 0 m t)
theorem machine (ho : Weak.Interface o q (bits n b) U) (h : WL.Sized b A)
    (hc : Cost.Bits b (C:ℝ)) (he : Cost.Bits b (ε:ℝ)) :
    let w := width n b
    let a := encodePart (Occ.first (Fin n))
    (Trace.advance (step o))^[budget n b U]
      (start α n a (record w 0) (memory w (input A C ε)) (tableE b ε) a) =
      expected α q U b A C ε := by
  intro w a
  let k := limit n ε
  let m := memory w (seed A (delta A C ε))
  let t := tableE b ε
  let d := record w 0
  have le : k ≤ n := min_le_left _ _
  have p := (Calib.run h hc he).lift (g := step o) (.prep a a d)
    (by intro x y u; simp only [step,u])
  have goal : Within (step o) (budget n b U)
      (start α n a d (memory w (input A C ε)) t a) (expected α q U b A C ε) := by
    refine p.trans (.cons rfl ?_)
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
        have u := Blocks.Loop.machine ho (h.mono (larger n b)) (small h hc he) k
        dsimp only at u
        rw [WL.Bill.exactOut] at u
        have g := (Within.fromRun u).lift (g:=step o) (.active t)
          (by intro x y v; simp only [step,v,Option.map_some])
        refine ((enter o t m a a d hk).trans g).mono ?_
        unfold Blocks.Loop.totalTime
        gcongr
      · rw [ite_eq_right hk]
        have e : k = n := by omega
        have g := scan o t m a a d 0 le
        rw [e,Nat.sub_self] at g
        change Within (step o) _ (.splitAt n k 0 t m a a d) (.singletons n t m a a d)
        rw [e]
        exact (g.trans (.one rfl)).mono (by omega)
    · have f : step o (.decideAt n k t m a a d (decide (η A C ε ≤ 0))) =
          some (.trivial n k t m a a d) := by
        by_cases u : k = 0
        · simp [step,u]
        · have v := le_of_not_gt (fun p => ok ⟨Nat.pos_of_ne_zero u,p⟩)
          simp [step,v]
      unfold expected
      dsimp only
      rw [ite_eq_right ok]
      exact (Within.one f).mono (Nat.le_add_left _ _)
  apply goal.run
  unfold expected
  dsimp only
  split
  · split <;> rfl
  · rfl
end GraphRegularity.Gate.Calib.Route
