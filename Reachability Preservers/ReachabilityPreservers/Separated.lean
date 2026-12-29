import ReachabilityPreservers.CutLoop

namespace ReachabilityPreservers
namespace MDGC.Sep
variable {V : Type*} [LinearOrder V] [Fintype V]

def run (t : Tree V) (Q : Graph V) := loop t Q (limit t Q) []

theorem run_ok (t : Tree V) (Q : Graph V) (fixed : shape t = t)
    (ok : 1 ≤ funds t Q) :
    let v := run t Q
    Checked t Q v ∧ v.active.Nodup ∧ v.rounds = v.active.length+1 ∧
      v.rounds ≤ limit t Q+1 := by
  have m := loop_ok fixed ((can_tree fixed).mpr ok) (limit t Q) [] (by simp) (by simp)
    (by simp)
  have l := m.fresh.length_le_of_subset m.contained
  rw [← limit_eq] at l
  exact ⟨m.check,m.fresh,m.rounds,m.rounds.le.trans (Nat.succ_le_succ l)⟩

def produce (t : Tree V) (Q : Graph V) : Tree V × Prices V :=
  if funds t Q < 1 then (t,⟨0,0,0⟩) else
  let v := (run t Q).solution
  (fill v.x [] t,combinePrices t v.z)

theorem passes (t : Tree V) (Q : Graph V) (fixed : shape t = t) :
    treeAccept t (produce t Q).1 Q (produce t Q).2 = true := by
  rw [treeAccept,Bool.or_eq_true,produce]
  split
  next g =>
    have b : nested 1 t := by simpa only [fixed] using (full t).2
    left;rw [Bool.and_eq_true]
    exact ⟨template_iff.mpr ⟨fixed,b⟩,decide_eq_true g⟩
  next g => exact Or.inr (run_ok t Q fixed (le_of_not_gt g)).1
end MDGC.Sep

namespace Cert
variable {V : Type*} [LinearOrder V] [Fintype V]
open Rounding MDGC

def separated (G : Graph V) (h : ℕ) : Submission V :=
  let f := fun Q => Network.produce G Q (Density.depth (Fintype.card V))
  let u := fun Q r => Sep.produce (pattern G r h) Q
  ⟨fun Q => (f Q).1,fun Q => (f Q).2,fun Q r => (u Q r).1,fun Q r => (u Q r).2⟩

theorem each (G Q : Graph V) (h : ℕ) : checkAt G Q h (separated G h) = true := by
  rw [checkAt,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨Network.passes _ _ _,fun r => Sep.passes _ _ ?_⟩
  rw [pattern,shape,fixed,fixed]

theorem verified (G P : Graph V) (h : ℕ) : audit G P h (separated G h) = true :=
  audit_iff.mpr fun Q _ _ => each G Q h

theorem separated_ratio [Nonempty V] {G P H : Graph V} {b : ℕ}
    (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ) (opt : SteinerOptimal G P H) :
    let s := separated G (3*b)
    let n := Fintype.card V
    let Z := Joint.law G P c (smallLaw G P s.flows (family s.trees (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card :=
  certified hn hb c (audit_iff.mp (verified G P _)) opt
end Cert
end ReachabilityPreservers
