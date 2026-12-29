import Directed.EmitWire
namespace Directed.Emit
open Poly Maker Height Finset Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B L : ℚ) (u : V → ℚ)

abbrev Message (V : Type) [Fintype V] (L : ℚ) :=
  Wire (Fintype.card V) (power (Fintype.card V) L)

def issue : Option (Message V L) :=
  (produce U B L u G a b).map (serialize (Emit.index V))

def verify (w : Message V L) :=
  graphCheck G U a b (Emit.index V) B (parse (Emit.index V) w)

def proposal (w : Message V L) (j : V) : ℚ :=
  if j ∈ U then readX (parse (Emit.index V) w) j else 1

theorem issue_spec {w : Message V L} (h : issue G U a b B L u = some w) :
    let p := parse (Emit.index V) w
    let R := rowSet G U a b
    verify G U a b B L w = true ∧ readX p = Maker.best R U B u ∧
    (Poly.supp (readY (labels (Emit.index V) R) p.2)).card ≤ Fintype.card V ∧
    proposal U L w = single G U B u a b := by
  obtain ⟨p,t,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c,r,k⟩ := produced U B L u G a b t
  simp only [verify,roundtrip]
  refine ⟨c,r,k,?_⟩
  funext j
  simp only [proposal,roundtrip,r]
  rfl

theorem issue_total (hu : ∀ x, 0 ≤ lift u x) (hc : ∀ x ∈ U, lift u x ≤ B)
    (hf : Far G (lift u) a b) (hb : (0:ℝ) ≤ B)
    (h : Small (coeffBits (Fintype.card V) L) (4*B)) :
    ∃ w, issue G U a b B L u = some w ∧ verify G U a b B L w = true ∧
      proposal U L w = single G U B u a b := by
  have e : (issue G U a b B L u).isSome = true := by
    rw [issue,Option.isSome_map,produce_iff]
    exact ⟨feasible_seed hu hc hf hb,h⟩
  obtain ⟨w,t⟩ := Option.isSome_iff_exists.mp e
  have y := issue_spec G U a b B L u t
  exact ⟨w,t,y.1,y.2.2.2⟩

def needs : Bool :=
  decide (Can G U a b ∧ ¬(1 ≤ 4*B ∧ (common G U a b).Nonempty))

def run : (V → ℚ) × Option (Message V L) :=
  if needs G U a b B then
    match issue G U a b B L u with
    | some w => (proposal U L w,some w)
    | none => (quick G U B u a b,none)
  else (quick G U B u a b,none)

theorem run_eq : (run G U a b B L u).1 = quick G U B u a b := by
  unfold run
  split
  next h =>
    obtain ⟨p,q⟩ := of_decide_eq_true h
    split
    next w t =>
      rw [quick,ite_eq_left p]
      simpa only [q,↓reduceDIte] using (issue_spec G U a b B L u t).2.2.2
    rfl
  rfl
end Directed.Emit
