import Directed.LiftReprice
namespace Directed.Potential
open Poly Height Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ) {n : ℕ}

def code (l : Tags n) : Word (n*(n+1)) := Emit.parseWord fun i =>
  let p : Fin n × Fin (n+1) := finProdFinEquiv.symm i
  binary (l p.1) p.2

def decode (n j : ℕ) : Tags n := fun i => Emit.parseWord fun u =>
  j.testBit (finProdFinEquiv (i,u)).val

theorem decode_code (l : Tags n) : decode n (code l).val = l := by
  funext i
  apply binary_inj
  funext u
  unfold decode
  rw [Emit.bit_back]
  change binary (code l) (finProdFinEquiv (i,u)) = _
  rw [code,Emit.bit_back]
  simp only [Equiv.symm_apply_apply]

def trial (l : Tags n) (j : ℕ) : Tags n := if j=0 then l else decode n (j-1)

def guess (ix : V ≃ Fin n) : Tags n := fun i =>
  let S := {ix.symm i}
  if Emit.validMask G U a b S then Emit.label ix true S else 0

variable {p : Plan V}
theorem found (l : Tags (Fintype.card V)) (h : Valid G U a b B p) :
    ∃ j, j ≤ 2^(Fintype.card V*(Fintype.card V+1)) ∧
      wins G U a b B (Emit.index V) (price p.1) (trial l j) = true := by
  obtain ⟨t,y,q⟩ := some_prices G U a b B h
  refine ⟨(code t).val+1,(code t).isLt,?_⟩
  rw [trial,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,decode_code]
  exact (wins_iff G U a b B _ t h.project).mpr ⟨y,q⟩

theorem stops (l : Tags (Fintype.card V)) (h : Valid G U a b B p) :
    ∃ j, wins G U a b B (Emit.index V) (price p.1) (trial l j) = true := by
  obtain ⟨j,_,e⟩ := found G U a b B l h
  exact ⟨j,e⟩

def scan (l : Tags (Fintype.card V)) (p : Plan V) (h : Valid G U a b B p) :=
  Nat.find (stops G U a b B l h)

theorem scan_spec (l : Tags (Fintype.card V)) (h : Valid G U a b B p) :
    let n := Fintype.card V
    let j := scan G U a b B l p h
    j ≤ 2^(n*(n+1)) ∧ wins G U a b B (Emit.index V) (price p.1) (trial l j) = true ∧
      (j = 0 ↔ ∃ y, Priced G U a b B (Emit.index V) (price p.1) l y) := by
  intro n j
  obtain ⟨k,bound,e⟩ := found G U a b B l h
  have s := Nat.find_spec (stops G U a b B l h)
  refine ⟨(Nat.find_min' _ e).trans bound,s,?_⟩
  rw [← wins_iff G U a b B _ l h.project]
  change wins _ _ _ _ _ _ _ (trial l j) = true at s
  constructor
  · intro a
    simpa [a,trial] using s
  intro good
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (stops G U a b B l h) (by simpa [trial] using good))
end Directed.Potential
