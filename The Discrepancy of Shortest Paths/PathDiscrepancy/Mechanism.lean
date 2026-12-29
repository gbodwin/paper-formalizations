import PathDiscrepancy.Pad
import PathDiscrepancy.Queries

/-! Fixed topology, one coordinate per undirected edge. The output space
and its measurable events are arbitrary. A common good event is required
for all queries at each input, as in the simultaneous max-norm guarantee. -/
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
variable {V I Ω R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev PriceVector (V R : Type*) := V × V → R
abbrev Answer (V R : Type*) := PriceVector V R → V × Bool → V × Bool → R → Prop

def valid (H : Finset (V × V)) (z : PriceVector V R) := ∀ e ∈ H, 0 ≤ z e

def neighbors (H : Finset (V × V)) (z z' : PriceVector V R) :=
  valid H z ∧ valid H z' ∧ ∑ e ∈ H, |z e - z' e| ≤ 1

def edgeCost (z : PriceVector V R) (u v : V × Bool) := z (readEdge (u,v))

def distance (H : Finset (V × V)) : Answer V R :=
  fun z u v r => (∃ p, route (adj H) u v p ∧ cost (edgeCost z) p = r) ∧
    ∀ q, route (adj H) u v q → r ≤ cost (edgeCost z) q

def rangeSum (T : V × Bool → V × Bool → List (V × Bool)) : Answer V R :=
  fun z u v r => cost (edgeCost z) (T u v) = r

/-- a denotes the multiplicative factor exp(ε), δ is additive and s is the
success probability. An output may carry more than the pair estimates. -/
def Feasible (E : Events Ω) (H : Finset (V × V)) (F : Answer V R)
    (a δ s : R) (d : ℕ) : Prop :=
  ∃ (μ : PriceVector V R → Prob E R) (out : Ω → V × Bool → V × Bool → R),
    (∀ z z', neighbors H z z' → ∀ B, E.ok B → (μ z).val B ≤ a * (μ z').val B + δ) ∧
    (∀ z, valid H z → ∃ A, E.ok A ∧ s ≤ (μ z).val A ∧
      ∀ o ∈ A, ∀ u v r, F z u v r → 2 * |r - out o u v| ≤ (d : R))

structure Regime (a δ s : R) (k d : ℕ) : Prop where
  pos : 0 < k
  size : k ≤ d
  mult : 0 ≤ a
  eps : a ≤ 2
  prob : s ≤ 1
  scale : 6 ≤ (k:R)*s
  privacy : (k:R)*δ ≤ 1

variable [DecidableEq V]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem edge_datum {w : V → V → R} (sym : ∀ u v, w u v = w v u)
    (Y : Finset V) (x : Word V) :
    edgeCost (datum w Y x) = price w (bit R Y x) := by
  funext u v
  unfold edgeCost readEdge
  cases u with
  | mk i b =>
    cases v with
    | mk j c =>
      cases b
      · rfl
      · exact price_symm w _ sym (j,c) (i,true)

omit [IsStrictOrderedRing R] in
theorem datum_valid_of {w : V → V → R} (nn : ∀ u v, 0 ≤ w u v)
    (Y : Finset V) (x : Word V) (hz : ∀ u, 0 ≤ bit R Y x u) (H : Finset (V × V)) :
    valid H (datum w Y x) := by
  intro e _
  unfold datum price
  split
  · exact hz _
  · exact nn _ _

theorem impossible (H : Finset (V × V)) {F : Answer V R} (E : Events Ω)
    {a δ s : R} {k d : ℕ} (params : Regime a δ s k d)
    {P : Finset I} {rows : I → Finset V} {Y : Finset V} (sep : Separated P rows Y k d)
    (w : V → V → R) (nn : ∀ u v, 0 ≤ w u v)
    (encoded : ∀ i ∈ P, ∃ (u v : V × Bool) (b : R), ∀ x,
      F (datum w Y x) u v (b + (query Y (rows i) x : R))) :
    ¬ Feasible E H F a δ s d := by
  classical
  rintro ⟨μ,out,dp,ok⟩
  let z := fun x => datum w Y x
  have nz : ∀ x, valid H (z x) := fun x => datum_valid_of nn _ x (bit_nn _ x) H
  choose A hm hs hacc using fun x => ok (z x) (nz x)
  choose u v b hf using encoded
  let estimate := fun o i => if h : i ∈ P then out o (u i h) (v i h) - b i h else 0
  refine no_linear sep params.pos params.size (fun x => μ (z x)) A estimate
    a δ s params.mult params.eps params.prob params.scale params.privacy ?_ hm hs ?_
  · intro x i B hB
    exact dp _ _ ⟨nz x,nz _,adjacent H w Y x i⟩ B hB
  intro x o ho i hi
  have acc := hacc x o ho _ _ _ (hf i hi x)
  rw [show estimate o i = out o (u i hi) (v i hi) - b i hi by simp [estimate,hi]]
  rw [show (query Y (rows i) x : R) - (out o (u i hi) (v i hi) - b i hi) =
      b i hi + (query Y (rows i) x : R) - out o (u i hi) (v i hi) by ring]
  exact acc

end PathDiscrepancy.Ordered
