import Directed.LiftHint
namespace Directed.Potential
open Height Poly Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) (l : Tags (Fintype.card V)) (p : Plan V)
    (S : Solver)

def probe (j : ℕ) :=
  S (hintQuery G U a b B (Emit.index V) (trial l j) (price p.1))

theorem probe_spec (r : Reliable S) (h : Valid G U a b B p) (j : ℕ) :
    let hit := probe G U a b B l p S j
    let t := trial l j
    (hit.isSome = true ↔ wins G U a b B (Emit.index V) (price p.1) t = true) ∧
    ∀ y, hit = some y → Priced G U a b B (Emit.index V) (price p.1) t y := by
  let q := hintQuery G U a b B (Emit.index V) (trial l j) (price p.1)
  have ok : q.Correct (S q) := r _
  intro hit t
  have e := hint_iff G U a b B (Emit.index V) t h.project
  rw [wins_iff G U a b B _ t h.project]
  change q.Correct hit at ok
  cases z : hit with
  | none =>
    rw [z] at ok
    exact ⟨⟨fun z => (nomatch z),fun ⟨y,f⟩ => (ok ⟨_,(e y).mpr f⟩).elim⟩,
      fun _ z => nomatch z⟩
  | some y =>
    rw [z] at ok
    have t := (e y).mp ok
    exact ⟨⟨fun _ => ⟨_,t⟩,fun _ => rfl⟩,fun _ g => (Option.some.inj g) ▸ t⟩

theorem finite (r : Reliable S) (h : Valid G U a b B p) :
    ∃ j, (probe G U a b B l p S j).isSome = true := by
  obtain ⟨j,w⟩ := stops G U a b B l h
  exact ⟨_,(probe_spec G U a b B l p S r h j).1.mpr w⟩

def firstHit (r : Reliable S) (h : Valid G U a b B p) :=
  Nat.find (finite G U a b B l p S r h)

theorem first_eq (r : Reliable S) (h : Valid G U a b B p) :
    firstHit G U a b B l p S r h = scan G U a b B l p h := by
  have t := probe_spec G U a b B l p S r h
  exact le_antisymm
    (Nat.find_min' (finite G U a b B l p S r h) ((t _).1.mpr (scan_spec G U a b B l h).2.1))
    (Nat.find_min' (stops G U a b B l h) ((t _).1.mp
      (Nat.find_spec (finite G U a b B l p S r h))))

def solution (r : Reliable S) (h : Valid G U a b B p) :=
  (probe G U a b B l p S (firstHit G U a b B l p S r h)).get
    (Nat.find_spec (finite G U a b B l p S r h))

theorem solution_spec (r : Reliable S) (h : Valid G U a b B p) :
    let j := firstHit G U a b B l p S r h
    let y := solution G U a b B l p S r h
    probe G U a b B l p S j = some y ∧
      Priced G U a b B (Emit.index V) (price p.1) (trial l j) y := by
  intro j y
  have e : probe G U a b B l p S j = some y := (Option.some_get _).symm
  exact ⟨e,(probe_spec G U a b B l p S r h j).2 y e⟩

def extent (y : Fin (Fintype.card V) → ℚ) :=
  max (univ.sup fun i => bits (price p.1 i)) (univ.sup fun j => bits (y j))

def oraclePacket (r : Reliable S) (h : Valid G U a b B p) :=
  let j := firstHit G U a b B l p S r h
  let y := solution G U a b B l p S r h
  Emit.serialize (Emit.index V) (packet (extent p y) (price p.1) (trial l j) y)

theorem oracle_ok (r : Reliable S) (h : Valid G U a b B p) :
    Accepted G U a b B p (oraclePacket G U a b B l p S r h) := by
  let y := solution G U a b B l p S r h
  have fx (i : V) : Small (extent p y+1) (price p.1 i) :=
    (input _).mono ((le_sup (f:=fun i => bits (price p.1 i)) (mem_univ i)).trans
      ((le_max_left ..).trans (Nat.le_add_right ..)))
  have fy (i : Fin (Fintype.card V)) : Small (extent p y+1) (y i) :=
    (input _).mono ((le_sup (f:=fun i => bits (y i)) (mem_univ i)).trans
      ((le_max_right ..).trans (Nat.le_add_right ..)))
  simp only [Accepted,oraclePacket,Emit.roundtrip]
  exact packet_ok G U a b B _ h.project (solution_spec G U a b B l p S r h).2 fx fy
end Directed.Potential
