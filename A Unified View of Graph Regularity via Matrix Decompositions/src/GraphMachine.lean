import GraphCases
namespace GraphRegularity.Gate.GraphOut
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {e : Env} {d : Data n} {P : Occ.Part (Fin n)}
open Occ.Stack (encodePart)
variable {α : Type} (o : Weak.Port α) [NeZero n] {A : MatrixQ n} {δ C ε : ℚ}
variable {U : ℕ} {q : OracleQ n}
theorem closed (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (q : OracleQ n) (U : ℕ) :
    let w := Calib.width n b
    saved o (time n w) (.run (Calib.Route.expected α q U b A C ε))
      w (Occ.literal (Equiv.refl _) q U A true C ε) := by
  intro w
  let k := Calib.limit n ε
  let t := Calib.tableE b ε
  let a := encodePart (Occ.first (Fin n))
  let δ := Calib.delta A C ε
  have ha := h.mono (Calib.larger n b)
  have hp := Calib.small h hc he
  change saved o _ _ _ (Occ.generate (Equiv.refl _) q U A true (Calib.η A C ε)
    (Depth.Schedule.rounds ε))
  rw [← Depth.Schedule.cap_eq]
  unfold Calib.Route.expected Calib.limit Occ.generate
  dsimp only
  rw [Fintype.card_fin]
  split
  · split
    · unfold Occ.setup
      rw [Fintype.card_fin]
      let r := Occ.run (RR.config q U true A δ) k
      let d := weighted A δ
      have eq : (RefineRun.tab (RefineRun.pairs (Equiv.refl _))
          (Occ.edgeAt A d.u r.best)).1 = value .active d r.best := by
        funext p
        rw [RefineRun.tab_eq];rfl
      change saved o _ _ _ ⟨r.best,d.u,
        (RefineRun.tab (RefineRun.pairs (Equiv.refl _)) (Occ.edgeAt A d.u r.best)).1,_,_⟩
      rw [eq]
      exact active o ha hp t (record w r.score) (encodePart r.current) r.best
    · exact single o ha hp t (record w 0) a a
  · exact trivial o ha hp k t (record w 0) a

def budget (n b U : ℕ) := Calib.Route.budget n b U + time n (Calib.width n b)
def launch (α : Type) (n : ℕ) (a : Rows) (d m t : Store) (a' : Rows) :=
  State.run (Calib.Route.start α n a d m t a')
theorem machine (ho : Weak.Interface o q (Calib.bits n b) U) (h : WL.Sized b A)
    (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let m := memory w (Calib.input A C ε)
    let a := encodePart (Occ.first (Fin n))
    let Y := Occ.literal (Equiv.refl _) q U A true C ε
    ∃ f z v g, (Trace.advance (step o))^[budget n b U]
      (launch α n a (record w 0) m (Calib.tableE b ε) a) =
      .done n f (labels f Y.partition) (tables w Y) z v g := by
  intro w m a Y
  have u := (Within.fromRun (Calib.Route.machine ho h hc he)).lift (g:=step o) State.run
    (by intro i j e;simp only [step,e])
  obtain ⟨f,z,v,g,t⟩ := closed o h hc he q U
  exact ⟨f,z,v,g,(u.trans t).run rfl⟩
end GraphRegularity.Gate.GraphOut
