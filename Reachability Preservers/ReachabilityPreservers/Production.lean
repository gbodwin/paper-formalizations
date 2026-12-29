import ReachabilityPreservers.TreePrices
namespace ReachabilityPreservers

variable {V : Type*} [LinearOrder V] [Fintype V]
namespace MDGC
open Run Finset

def produce (t : Tree V) (Q : Graph V) : Tree V × Prices V :=
  if funds t Q < 1 then (t,⟨0,0,0⟩) else
  let v := (treeLP t Q).solve
  (fill v.x [] t,combinePrices t v.z)

theorem passes (t : Tree V) (Q : Graph V) (fixed : shape t = t) :
    treeAccept t (produce t Q).1 Q (produce t Q).2 = true := by
  rw [treeAccept,Bool.or_eq_true,produce]
  split
  next g =>
    left
    have b : nested 1 t := by simpa only [fixed] using (full t).2
    rw [Bool.and_eq_true]
    exact ⟨template_iff.mpr ⟨fixed,b⟩,decide_eq_true g⟩
  next g =>
    right
    let P := treeLP t Q
    let x := P.solve.x
    let z := combinePrices t P.solve.z
    have p : P.Ready := tree_ready ((can_tree fixed).mpr (le_of_not_gt g))
    obtain ⟨⟨a,f⟩,h,_,d⟩ := Problem.solved p
    have feasible : Feasible t (fill x [] t) Q :=
      ⟨(fill_shape _ _ _).trans fixed,(boundsList_iff t [] (fun _ => 1) x).mp a,
        (list_norm t Q x).mp f⟩
    have pos : 0 ≤ z.reward := h.nn fun _ _ => zero_le_one
    change treeCheck t (fill x [] t) Q z = true
    rw [treeCheck,Bool.and_eq_true,treePrimal_iff,decide_eq_true_eq]
    refine ⟨feasible,pos,le_antisymm ?_ (dual_bound pos feasible)⟩
    obtain ⟨y,r,ny,tight⟩ := attain z Q t [] z.initial zero_le_one
    obtain ⟨Y,uY⟩ := realized (r.trans fixed)
    have b : P.domOK Y := (boundsList_iff t [] (fun _ => 1) Y).mpr (by rw [uY]; exact ny)
    have k := d Y b
    change bill (fill x [] t) + P.solve.z (fun a => cutRow t Q a Y) ≤ bill (fill Y [] t) at k
    have e : P.solve.z (fun a => cutRow t Q a Y) = estimate z Q [] z.initial 1 (fill Y [] t)
        - z.reward := collected h t Q Y
    rw [e,uY,tight,mul_one] at k
    rw [Prices.amount]
    linarith
end MDGC

namespace Cert
open Rounding MDGC
/-- Compute certificates on demand from the graph, height and residual. -/
def build (G : Graph V) (h : ℕ) : Submission V :=
  let f := fun Q => Network.produce G Q (Density.depth (Fintype.card V))
  let u := fun Q r => MDGC.produce (pattern G r h) Q
  ⟨fun Q => (f Q).1,fun Q => (f Q).2,fun Q r => (u Q r).1,fun Q r => (u Q r).2⟩

theorem all_inputs (G Q : Graph V) (h : ℕ) : checkAt G Q h (build G h) = true := by
  rw [checkAt,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨Network.passes _ _ _,fun r => MDGC.passes _ _ ?_⟩
  rw [pattern,shape,fixed,fixed]

theorem built (G P : Graph V) (h : ℕ) : audit G P h (build G h) = true :=
  audit_iff.mpr fun Q _ _ => all_inputs G Q h

theorem produced [Nonempty V] {G P H : Graph V} {b : ℕ}
    (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ) (opt : SteinerOptimal G P H) :
    let s := build G (3*b)
    let n := Fintype.card V
    let Z := Joint.law G P c (smallLaw G P s.flows (family s.trees (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card :=
  certified hn hb c (audit_iff.mp (built G P _)) opt
end Cert
end ReachabilityPreservers
