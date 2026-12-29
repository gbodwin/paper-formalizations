import PartRefine
import PartCalibrate
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
namespace Branch
open GraphOut Occ.Word
open Occ.Stack (encodePart)
variable [NeZero n]
theorem closed (o : Weak.Port α) (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (q : OracleQ n) (U : ℕ) :
    let w := Calib.width n b
    saved o (GraphOut.time n w) (.run (expected α q U b A C ε))
      w (Occ.literal (Equiv.refl _) q U A false C ε) := by
  intro w
  let k := Count.limit n ε
  let t := Calib.tableE b ε
  let a := encodePart (Occ.first (Fin n))
  let δ := Calib.delta A C ε
  have ha := h.mono (Calib.larger n b)
  have hp := Calib.small h hc he
  change saved o _ _ _ (Occ.generate (Equiv.refl _) q U A false (Calib.η A C ε)
    (Count.rounds ε))
  rw [← Count.cap]
  unfold expected Count.limit Occ.generate
  dsimp only
  rw [Fintype.card_fin]
  split
  · split
    · unfold Occ.setup
      rw [Fintype.card_fin]
      let r := Occ.run (RR.config q U false A δ) k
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


def finish (o : Weak.Port α) : Box Request Output where
  S := State α
  start x := .mask x.1 0 x.2.1 x.2.2.1 x.2.2.2.1 [none] [none] x.2.2.2.2.1 x.2.2.2.2.2
  step := step o
  out
    | .emit (.done n f a t z m g) => some (n,f,a,t,z,m,g)
    | _ => none
def duration (n b U : ℕ) := n+1+(budget n b U+GraphOut.time n (Calib.width n b))
theorem finalT (ho : Weak.Interface o q (Calib.bits n b) U)
    (h : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let Y := Occ.literal (Equiv.refl _) q U A false C ε
    ∃ y, (finish o).Runs (duration n b U)
      (n,Count.limit n ε,Calib.tableE b ε,memory w (seed A (Calib.delta A C ε)),
        record w 0,decide (Calib.η A C ε ≤ 0)) y ∧ produced w Y y := by
  intro w Y
  obtain ⟨f,z,m,g,v⟩ := closed o h hc he q U
  have j := v.lift (g:=step o) .emit (by intro x y h;simp only [step,h,Option.map_some])
  have u := machine ho h hc he
  dsimp only at u
  rw [Launch.encode] at u
  exact ⟨_,⟨_,(masks o _ _ [none] [none] _ n 0 _ _).trans (u.trans j),rfl,rfl⟩,f,z,m,g,rfl⟩
end Branch
end GraphRegularity.Gate.Trial.Partition
