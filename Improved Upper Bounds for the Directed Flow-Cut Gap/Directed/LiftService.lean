import Directed.LiftTie
namespace Directed.Potential
open Height Poly
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ)

abbrev Reply (V : Type) [Fintype V] (B : ℚ) :=
  Σ p : Plan V, Emit.Wire (Fintype.card V) (width B p)

def service (S : Solver) : Option (Reply V B) := do
  let p ← request G U a b B S
  let w ← deliver G U a b B (guess G U a b (Emit.index V)) p
  return ⟨p,w⟩

theorem service_spec (S : Solver) {v : Reply V B} (h : service G U a b B S = some v) :
    Valid G U a b B v.1 ∧ Accepted G U a b B v.1 v.2 := by
  unfold service at h
  obtain ⟨p,_,t⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,e,r⟩ := Option.bind_eq_some_iff.mp t
  cases r
  exact ⟨(deliver_iff ..).mp (Option.isSome_iff_exists.mpr ⟨_,e⟩),delivered G U a b B _ p e⟩

theorem service_total {S : Solver} (r : Reliable S) {x} (h : Paths G U a b B x) :
    ∃ v, service G U a b B S = some v := by
  have t := result G U a b B r
  unfold service
  cases e : request G U a b B S with
  | none =>
    rw [e] at t
    exact (t ⟨x,h⟩).elim
  | some p =>
    rw [e] at t
    obtain ⟨w,f⟩ := Option.isSome_iff_exists.mp
      ((deliver_iff G U a b B (guess G U a b (Emit.index V)) p).mpr t)
    exact ⟨⟨p,w⟩,by simp [f]⟩

theorem service_iff {S : Solver} (r : Reliable S) :
    (service G U a b B S).isSome = true ↔ ∃ x, Paths G U a b B x := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_,e⟩ => ⟨_,(service_spec G U a b B S e).1.project⟩,
    fun ⟨_,h⟩ => service_total G U a b B r h⟩

omit [LinearOrder V] in
theorem width_limit (p : Plan V) {k : ℕ} (h : ∀ i, bits (price p.1 i) ≤ k) :
    width B p ≤ max (radius (Fintype.card V+1) (bits (4*B))) k :=
  max_le_max le_rfl (Finset.sup_le fun i _ => h i)

theorem service_paper (S : Solver) {v : Reply V B} (h : service G U a b B S = some v)
    (hb : 0 ≤ B) :
    let z := Emit.parse (Emit.index V) v.2
    let w := Maker.lift (restore U (readX z))
    Emit.inspect G U a b (Emit.index V) B z = true ∧ Original G U a b (B:ℝ) w ∧
      ∀ y, Original G U a b (B:ℝ) y → ∑ i ∈ U, w i ≤ ∑ i ∈ U, y i := by
  obtain ⟨q,c,e⟩ := service_spec G U a b B S h
  simp only [e]
  exact ⟨c,q.paper hb⟩
end Directed.Potential
