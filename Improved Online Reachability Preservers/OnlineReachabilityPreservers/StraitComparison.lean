import OnlineReachabilityPreservers.StraitCapacity
import OnlineReachabilityPreservers.SeparatorComparison

/-! For the printed comparison, it suffices to handle simultaneous
maximizers satisfying both the diameter and the route packing tests. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {k C : ℕ}

def RoutingTest (k C : ℕ) : Prop :=
  ∀ ⦃n p B : ℕ⦄, 0 < n → 0 < p → FullMaximum n p k B →
    ∀ rows : Family n p, LiteralHalf k rows →
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) →
      Short rows → ManyRoutes rows → mass rows ≤ C*B

theorem ShortTest.routing (test : ShortTest k C) : RoutingTest k C := by
  intro n p B hn hp full rows lit top short _
  exact test hn hp full rows lit top short

theorem RoutingTest.ratio (three : 3 ≤ k) (test : RoutingTest k C) :
    Ratio k (10*(C+3)) := by
  by_contra no
  obtain ⟨n,p,B,hn,hp,rows,ss,legal,top,h⟩ := minimizing no
  have high : (C+3)*(n+p) < mass rows :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.high
  have long := (h.drop.expansion ss legal high).length ss
  have inj := nontrivial_halfFree_paths_injective ss (fun i => by have := long i; omega)
    (by omega : 2 ≤ k) legal
  have lit : LiteralHalf k rows :=
    ⟨inj,fun i => ⟨List.length_pos_iff.mp (by have := long i; omega),ss i⟩,legal⟩
  have low := test hn hp h.full rows lit top ((h.cut ss legal).short ss)
    (h.many_routes ss legal (by omega))
  exact h.high.not_ge (low.trans (Nat.mul_le_mul (by omega) (by omega)))

theorem RoutingTest.printed (three : 3 ≤ k) (test : RoutingTest k C) :
    Printed k ((10*(C+3)+1)*(18*fullFixedCutoffLoss k)) :=
  (test.ratio three).printed (by omega)

theorem printed_iff_routing (three : 3 ≤ k) :
    (∃ C, Printed k C) ↔ ∃ C, RoutingTest k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,(short_of_printed h).routing⟩,fun ⟨_,h⟩ => ⟨_,h.printed three⟩⟩

end OnlineReachabilityPreservers.Comparison.Separator
