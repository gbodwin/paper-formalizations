import Spanning.ExposureStep
import Spanning.CellTree

namespace Spanning.Lower.Exposure
open Finset
variable {V X Y : Type} [DecidableEq V] {s d : ℕ}

/-- Local counting hypotheses for reply fibers only. Context may use
the entire common transcript, but cannot depend on future probes. -/
structure Regular (M : X → Matching V s) (N : Y → Matching V s)
    (R : ℕ → Finset X → Finset Y → Prop) (d : ℕ) : Prop where
  step : ∀ t S T, R (t+1) S T → ∀ p : PortPair V s,
    let f := fun x => (M x).mate p
    let g := fun y => (N y).mate p
    ∃ U a b, (∀ r ∈ U, (part S f r).card = a) ∧ (∀ r ∈ U, (part T g r).card = b) ∧
      d*(bad S f U).card ≤ S.card ∧ d*(bad T g U).card ≤ T.card ∧
      ∀ r ∈ U, R t (part S f r) (part T g r)

def decision (M : X → Matching V s) (Q : Cells V s Bool) (x : X) :=
  (Q.run (M x)).1

theorem adaptive {M : X → Matching V s} {N : Y → Matching V s}
    {R : ℕ → Finset X → Finset Y → Prop} (reg : Regular M N R d)
    (Q : Cells V s Bool) (t : ℕ) (S : Finset X) (T : Finset Y) (ok : R t S T)
    (left : ∀ x ∈ S, (Q.run (M x)).2 ≤ t) (right : ∀ y ∈ T, (Q.run (N y)).2 ≤ t) :
    d*yes S (decision M Q)*T.card ≤ d*yes T (decision N Q)*S.card+2*t*S.card*T.card := by
  induction Q generalizing t S T with
  | done b =>
    cases b
    · simp [yes,decision,Cells.run]
    · simp only [yes,decision,Cells.run,filter_true]
      rw [mul_right_comm d S.card T.card]
      exact Nat.le_add_right ..
  | probe p next ih =>
    by_cases se : S = ∅
    · simp [se,yes]
    by_cases te : T = ∅
    · simp [te,yes]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr se
    cases t with
    | zero =>
      have c := left x hx
      simp [Cells.run] at c
    | succ t =>
      let f := fun x => (M x).mate p
      let g := fun y => (N y).mate p
      obtain ⟨U,a,b,l,r,u,v,step⟩ := reg.step t S T ok p
      rw [Nat.mul_succ 2 t]
      apply one_step S T f g U _ _ l r u v
      intro z hz
      have el (w) (m : w ∈ part S f z) : (M w).mate p = z := (mem_filter.mp m).2
      have er (w) (m : w ∈ part T g z) : (N w).mate p = z := (mem_filter.mp m).2
      have hb := ih z t _ _ (step z hz) (fun w m => by
        have h := left w (mem_filter.mp m).1
        simp only [Cells.run,el w m,Nat.add_le_add_iff_right] at h
        exact h) (fun w m => by
        have h := right w (mem_filter.mp m).1
        simp only [Cells.run,er w m,Nat.add_le_add_iff_right] at h
        exact h)
      change d*yes (part S f z) _*(part T g z).card ≤
        d*yes (part T g z) _*(part S f z).card + 2*t*(part S f z).card*(part T g z).card at hb
      rw [l z hz,r z hz] at hb
      have eqL : yes (part S f z) (decision M (.probe p next)) =
          yes (part S f z) (decision M (next z)) := by
        unfold yes
        exact congrArg Finset.card (filter_congr (fun w m => by simp [decision,Cells.run,el w m]))
      have eqR : yes (part T g z) (decision N (.probe p next)) =
          yes (part T g z) (decision N (next z)) := by
        unfold yes
        exact congrArg Finset.card (filter_congr (fun w m => by simp [decision,Cells.run,er w m]))
      rw [eqL,eqR]
      exact hb

end Spanning.Lower.Exposure
