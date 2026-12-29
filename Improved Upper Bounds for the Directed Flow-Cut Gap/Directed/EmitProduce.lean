import Directed.EmitSearch
import Directed.EmitCheck
namespace Directed.Emit
open Poly Maker Height Finset
variable {V : Type} [Fintype V] [LinearOrder V] (R : Finset (Finset V)) (U : Finset V)
    (B L : ℚ) (u : V → ℚ)

def objective (_ : V) := (-1:ℚ)

theorem zeroDual : LP.Dual (matrix R) objective (fun _ => 0) := by simp [LP.Dual,objective]

abbrev ordering : LinearOrder (V ⊕ ↥R) :=
  let l := labels (Emit.index V) R
  { LinearOrder.lift' l l.injective with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := by
      intro x y
      let o := LinearOrder.lift' l l.injective
      exact (o.compare_eq_compareOfLessAndEq x y).trans (by congr 1) }

def cached {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : I → J → ℚ} {c : I → ℚ} {d z : J → ℚ} {e : ℕ}
    (l : I ↪ Word (Fintype.card J+1)) (h : Target A c d z e) :=
  let t := (Program.cache (univ.sort (· ≤ ·)) z).read
  generate l (show Target A c d t e by unfold t; rw [Program.cache_eq]; exact h)

theorem cached_eq {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : I → J → ℚ} {c : I → ℚ} {d z : J → ℚ} {e : ℕ}
    (l : I ↪ Word (Fintype.card J+1)) (h : Target A c d z e) :
    cached l h = generate l h := by
  simp only [cached,Program.cache_eq]

theorem cached_spec {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : I → J → ℚ} {c : I → ℚ} {d z : J → ℚ} {e : ℕ}
    (l : I ↪ Word (Fintype.card J+1)) (h : Target A c d z e) :
    let p := cached l h
    Poly.check A c d l p = true ∧ readX p = z ∧ readY l p.2 = recover h ∧
      (Poly.supp (readY l p.2)).card ≤ Fintype.card J := by
  rw [cached_eq]
  exact generate_spec l h

def make (hx : LP.Primal (matrix R) (rhs R B) (seed U u))
    (hb : Small (coeffBits (Fintype.card V) L) (4*B)) :
    Packet V (Fintype.card V) (power (Fintype.card V) L) :=
  let l := labels (Emit.index V) R
  letI := ordering R
  cached l (target hx (zeroDual R) (entries R) (matrix_bound R hb).rhs (matrix_bound R hb).cost)

theorem make_spec (hx : LP.Primal (matrix R) (rhs R B) (seed U u))
    (hb : Small (coeffBits (Fintype.card V) L) (4*B)) :
    let l := labels (Emit.index V) R
    let p := make R U B L u hx hb
    Poly.check (matrix R) (rhs R B) objective l p = true ∧
      readX p = Maker.best R U B u ∧ (Poly.supp (readY l p.2)).card ≤ Fintype.card V := by
  intro l p
  let := ordering R
  obtain ⟨c,r,_,k⟩ :=
    cached_spec l (target hx (zeroDual R) (entries R) (matrix_bound R hb).rhs (matrix_bound R hb).cost)
  refine ⟨c,r.trans ?_,k⟩
  unfold Maker.best
  congr 1

variable (G : V → V → Prop) [DecidableRel G] (a b : V)

def produce : Option (Packet V (Fintype.card V) (power (Fintype.card V) L)) :=
  let m := coeffBits (Fintype.card V) L
  if h : primal G U a b (seed U u) B = true ∧
      (4*B).num.natAbs ≤ 2^m ∧ (4*B).den ≤ 2^m then
    some (make (rowSet G U a b) U B L u ((primal_iff ..).mp h.1) h.2)
  else none

theorem produce_iff :
    (produce U B L u G a b).isSome = true ↔
      LP.Primal (matrix (rowSet G U a b)) (rhs (rowSet G U a b) B) (seed U u) ∧
      Small (coeffBits (Fintype.card V) L) (4*B) := by
  unfold produce
  dsimp only
  rw [← primal_iff]
  unfold Small
  split <;> simp_all

theorem produced {p} (h : produce U B L u G a b = some p) :
    let R' := rowSet G U a b
    let l := labels (Emit.index V) R'
    graphCheck G U a b (Emit.index V) B p = true ∧
      readX p = Maker.best R' U B u ∧ (Poly.supp (readY l p.2)).card ≤ Fintype.card V := by
  unfold produce at h
  dsimp only at h
  split at h
  next q =>
    cases h
    rw [graph_equiv]
    exact make_spec _ _ _ _ _ _ _
  contradiction
end Directed.Emit
