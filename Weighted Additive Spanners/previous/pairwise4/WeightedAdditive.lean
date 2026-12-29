import WeightedAdditive.Purchases
import WeightedAdditive.Statements
open Finset
open scoped Classical
namespace Independent
variable {V : Type} {G : WA.Graph V} {H A : WA.Ed V} {x y : V} {a : ℝ}

/-- Independent cost semantics. Only adjacency in a supplied edge set and a weight
function occur here. No shortest path oracle, missing-edge data or support indices. -/
inductive Walk (w : Sym2 V → ℝ) (H : WA.Ed V) : V → V → ℝ → Prop where
  | empty (s : V) : Walk w H s s 0
  | cons {u v t c} : s(u,v) ∈ H → Walk w H v t c → Walk w H u t (w s(u,v) + c)

theorem fromPath {F : WA.Ed V} {Z : Finset V} {m : ℕ}
    (p : WA.Path G F x y a m A Z) (sub : A ⊆ H) : Walk G.w H x y a := by
  induction p with
  | nil => exact .empty _
  | step _ _ ih =>
    obtain ⟨e,h⟩ := insert_subset_iff.mp sub
    exact .cons e (ih h)

theorem fromCan (h : WA.Can G H x y a) : ∃ b ≤ a, Walk G.w H x y b := by
  obtain ⟨b,le,_,_,q⟩ := h
  exact ⟨b,le,fromPath q (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero q.cost)))⟩

theorem toCan (s : H ⊆ G.E) (p : Walk G.w H x y a) : WA.Can G H x y a := by
  induction p with
  | empty => exact WA.Can.refl ..
  | cons e _ ih => exact (WA.Can.edge (s e) e).add ih

def Preserves (G : WA.Graph V) (H : WA.Ed V) (P : Finset (V × V)) (c : ℝ) :=
  H ⊆ G.E ∧ ∀ p ∈ P, ∀ a, Walk G.w G.E p.1 p.2 a →
    ∃ b ≤ a+c, Walk G.w H p.1 p.2 b

theorem equivalent {P : Finset (V × V)} {c : ℝ} :
    WA.Spans G H P c ↔ Preserves G H P c := by
  rw [WA.spans_iff_walks]
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨sub,fun p hp a w => fromCan (h p hp a (toCan Subset.rfl w))⟩
  rintro ⟨sub,h⟩
  refine ⟨sub,fun p hp a u => ?_⟩
  obtain ⟨t,ht,q⟩ := fromCan u
  obtain ⟨b,hb,w⟩ := h p hp t q
  exact (toCan sub w).weaken (by linarith)

variable [Fintype V]
local notation "n" => Fintype.card V

/-- Single universal type check with explicit exponents in the separate walk model. -/
theorem scope (G : WA.Graph V) (P : Finset (V × V)) (S : Finset V) :
    (∃ H, Preserves G H P (2*G.W) ∧ #H^3 ≤ 9228^3*n^3*#P) ∧
    (∃ H, Preserves G H P (4*G.W) ∧ #H^7 ≤ 453003300^7*n^7*#P^2) ∧
    (∃ H, Preserves G H P (8*G.W) ∧ #H^4 ≤ 3378^4*n^4*#P) ∧
    (∃ H, Preserves G H (S ×ˢ S) (4*G.W) ∧ #H^2 ≤ 14^2*n^2*#S) ∧
    (∃ H, Preserves G H univ (2*G.W) ∧ #H^2 ≤ 18^2*n^3) ∧
    (∃ H, Preserves G H univ (4*G.W) ∧ #H^5 ≤ 151001100^5*(Nat.log 2 (n*n)+1)^5*n^7) ∧
    (∃ H, Preserves G H univ (8*G.W) ∧ #H^3 ≤ 18^3*n^4) := by
  obtain ⟨A,ha,sa⟩ := WA.theorem1 G P
  obtain ⟨⟨B,hb,sb⟩,⟨F,hf,sf⟩⟩ := WA.theorem2 G P
  obtain ⟨⟨C,hc,sc⟩,⟨J,hj,sj⟩⟩ := WA.theorem3 G P
  obtain ⟨D,hd,sd⟩ := WA.theorem4 G S
  obtain ⟨E,he,se⟩ := WA.theorem10 G
  refine ⟨⟨A,equivalent.mp ha,sa.trans ?_⟩,⟨B,equivalent.mp hb,sb.trans ?_⟩,
    ⟨C,equivalent.mp hc,sc.trans ?_⟩,⟨D,equivalent.mp hd,sd.trans ?_⟩,
    ⟨E,equivalent.mp he,se.trans ?_⟩,⟨F,equivalent.mp hf,sf.trans ?_⟩,
    ⟨J,equivalent.mp hj,sj.trans ?_⟩⟩ <;> apply le_of_eq <;> ring

end Independent
