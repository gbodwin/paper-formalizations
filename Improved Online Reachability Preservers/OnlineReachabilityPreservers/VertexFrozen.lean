import OnlineReachabilityPreservers.VertexChoice

/-! Starting-average cleaning with an explicit numerical bound in place
of any structural hypothesis on the vertex copies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Finset Detour OrderedExpansion AllCrossings Slender DescendingReturn
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ}

def FitsDegrees (rows : Fin p → List (Fin n)) (h D L : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  0 < D*L*D ∧ 10*(cost n p h D L + capped rows (4*M/n) (toll p h D L)) ≤ M

theorem repair_of_cost (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (pay : FitsDegrees rows h D L) :
    Splice.Repairable rows h := by
  let M := ∑ i, (rows i).length
  obtain ⟨pos,fits⟩ := pay
  obtain ⟨out,sub,quiet,off,price⟩ := VertexTrace.choose ss free large pos (4*M/n)
  exact repair ss free sub quiet off (by unfold M at price; omega)

theorem half_start (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Fits n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card
      (slots rows (4*(∑ i, (rows i).length)/p))) (pay : FitsDegrees rows h D L) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  Slender.half_start rows ss free large hn hp r
    (Or.inr (repair_of_cost rows ss free large pay))

theorem literal_half_start (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (r : Fits n p h (∑ i, (rows i).length)
      (eligible rows (4*(∑ i, (rows i).length)/p)).card
      (slots rows (4*(∑ i, (rows i).length)/p))) (pay : FitsDegrees rows h D L) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean :=
  Slender.literal_half_start rows distinct ne ss free large hn hp r
    (Or.inr (repair_of_cost rows ss free large pay))

end OnlineReachabilityPreservers.VertexTrace
