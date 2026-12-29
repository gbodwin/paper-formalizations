import Spanning.TestHits
import Mathlib.Data.Fintype.Option

namespace Spanning.Lower
open Finset

abbrev Socket (s : ℕ) := Bool × Fin s
abbrev Bundle (V : Type) (s : ℕ) := V × Option (Socket s)
abbrev PortPair (V : Type) (s : ℕ) := V × Fin s × Fin s

/-- Use one of the two ports of each matched pair as representative.
The number of ports per vertex can be as large as s². -/
structure Packed (V E : Type) (s : ℕ) where
  src : E → PortPair V s
  dst : E → V
  inj : Function.Injective src

namespace Packed
variable {n s : ℕ} {V E : Type}
    (L : Bundle V s ≃ Vertex n) (P : Packed V E s)

def wire (e : E) : Vertex n × Vertex n :=
  key (L ((P.src e).1,some (false,(P.src e).2.1)))
      (L (P.dst e,some (true,(P.src e).2.2)))

def spoke (t : V × Socket s) : Vertex n × Vertex n :=
  key (L (t.1,none)) (L (t.1,some t.2))

theorem wire_injective : Function.Injective (P.wire L) := by
  intro e f eq
  rcases Frame.key_cases eq with a|a
  · have x := L.injective a.1
    have y := L.injective a.2
    simp only [Prod.mk.injEq,Option.some.injEq] at x y
    exact P.inj (Prod.ext x.1 (Prod.ext x.2.2 y.2.2))
  · have t := L.injective a.1
    simp at t

theorem wire_ne_spoke (e : E) (t : V × Socket s) : P.wire L e ≠ spoke L t := by
  intro h
  rcases Frame.key_cases h with a|a
  · have := L.injective a.1
    simp at this
  · have := L.injective a.2
    simp at this

theorem key_lt {x y : Vertex n} (h : x ≠ y) : (key x y).1 < (key x y).2 := by
  rcases lt_or_gt_of_ne h with a|a
  · simpa only [key,min_eq_left a.le,max_eq_right a.le] using a
  · simpa only [key,min_eq_right a.le,max_eq_left a.le] using a

variable [Fintype V] [Fintype E]

def graph : Graph (Vertex n) := univ.image (P.wire L) ∪ univ.image (spoke L)

theorem simple : Simple (P.graph L) := by
  intro e h
  rcases mem_union.mp h with m|m <;> obtain ⟨z,_,rfl⟩ := mem_image.mp m
  · apply key_lt
    intro eq
    have := L.injective eq
    simp at this
  · apply key_lt
    intro eq
    have := L.injective eq
    simp at this

noncomputable def input : Input n where
  graph := P.graph L
  simple := P.simple L
  neighbors := raw (P.graph L)
  unique _ := nodup_toList _
  exactList := raw_mem _

include L in
omit [Fintype E] in
theorem bundle_count : n = Fintype.card V * (2*s+1) := by
  simpa [Bundle,Socket,Vertex] using (Fintype.card_congr L).symm

end Packed
end Spanning.Lower
