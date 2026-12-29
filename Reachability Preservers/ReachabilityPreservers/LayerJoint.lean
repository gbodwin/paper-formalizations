import ReachabilityPreservers.LayerRun
namespace ReachabilityPreservers.Network.Layer
open Rounding
variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem bounded_direct (G Q : Graph V) :
    let x := Direct.send G Q
    x.scale ≤ 2*Q.card ∧ (∀ e, x.cap e ≤ Q.card) ∧ (∀ q, x.value q ≤ Q.card) ∧
    (∀ q i e, x.flux q i e ≤ Q.card) ∧ (∀ q i u, x.pos q i u ≤ Q.card) := by
  have a (p) : Direct.weight G Q p ≤ Q.card := by unfold Direct.weight;split <;> simp
  refine ⟨Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right),a,a,?_,?_⟩
  · intro p i e
    simp only [Direct.send,point]
    split
    · exact a _
    exact Nat.zero_le _
  intro p i u
  simp only [Direct.send,point]
  split
  · exact a _
  exact Nat.zero_le _

theorem no_fallback {f : Short.Oracle} (h : Short.Correct f)
    (G Q : Graph V) (k : ℕ) (r : V) :
    (solve f G Q (Density.depth (Fintype.card V))).1 ≠ .fallback ∧
    (1 ≤ MDGC.funds (MDGC.pattern G r k) Q →
      MDGC.Sparse.passes f (MDGC.pattern G r k) Q = true ∧
      MDGC.Sparse.service f G k Q r = MDGC.Sparse.candidate f (MDGC.pattern G r k) Q) := by
  refine ⟨bypass h _ _ _,fun u => MDGC.Sparse.direct ?_ h u⟩
  rw [MDGC.pattern,MDGC.shape,MDGC.fixed,MDGC.fixed]

theorem combined [Nonempty V] (f : Short.Oracle) {G P H : Graph V} {b : ℕ}
    (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ) (opt : SteinerOptimal G P H) :
    let n := Fintype.card V
    let X := MDGC.Sparse.service f G (3*b)
    let Z := Joint.law G P c (smallLaw G P (tables f G) (MDGC.family X (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (MDGC.overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card :=
  MDGC.approximation hn hb c (MDGC.Sparse.solves f G P _) (refines f G P) opt

end ReachabilityPreservers.Network.Layer
