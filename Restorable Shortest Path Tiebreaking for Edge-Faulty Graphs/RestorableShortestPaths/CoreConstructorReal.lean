import RestorableShortestPaths.CoreConstructor
import RestorableShortestPaths.CoreReal
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Theorem 23 on finite simple graphs with unit real weights

The standard input is a binary edge list of a graph on vertices 0,…,n−1.
The record coding is injective. This module ties the operation count to
the cardinality of the undirected edge set and interprets the computed
binary numerator and denominator in the real-valued statement.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {n : Nat}

def undirected (a : Arc V) : Sym2 V := s(a.1,a.2)

theorem undirected_eq {a b : Arc V} : undirected a = undirected b ↔ SameEdge a b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨z,w⟩ := b
  simp only [undirected,SameEdge,Sym2.eq_iff,Prod.swap_prod_mk,Prod.mk.injEq]
  grind

theorem Presentation.size {H : SimpleGraph V} [Fintype H.edgeSet] {E : Route V}
    (h : Presentation (Graph.ofSimpleGraph H) E) : E.length = H.edgeFinset.card := by
  classical
  have hnd : (E.map undirected).Nodup :=
    List.pairwise_map.mpr (h.unique.imp (fun hn he => hn (undirected_eq.mp he)))
  have heq : (E.map undirected).toFinset = H.edgeFinset := by
    ext a
    induction a using Sym2.ind with
    | _ x y =>
      rw [List.mem_toFinset,List.mem_map,SimpleGraph.mem_edgeFinset,H.mem_edgeSet]
      constructor
      · rintro ⟨b,hb,he⟩
        have hs : SameEdge b (x,y) := undirected_eq.mp he
        exact sameEdge_adj hs (h.valid b hb)
      · intro hadj
        obtain ⟨e,he,hs⟩ := h.cover hadj
        exact ⟨e,he,undirected_eq.mpr hs⟩
  rw [← heq,List.toFinset_card_of_nodup hnd,List.length_map]

namespace Binary

def vertexCode (x : Fin n) : Bits := (List.range (n.log2 + 1)).map x.val.testBit

theorem vertex_width (x : Fin n) : (vertexCode x).length = n.log2 + 1 := by
  simp [vertexCode]

theorem vertex_injective : Function.Injective (@vertexCode n) := by
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n.log2 + 1
  · exact List.map_inj_left.mp he i (List.mem_range.mpr hi)
  · have hn : n < 2 ^ i :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (Nat.lt_trans x.isLt hn),
      Nat.testBit_lt_two_pow (Nat.lt_trans y.isLt hn)]

theorem records_injective : Function.Injective (records (@vertexCode n)) := by
  unfold records
  apply List.map_injective_iff.mpr
  intro a b he
  have hh := List.append_inj he ((vertex_width a.1).trans (vertex_width b.1).symm)
  exact Prod.ext (vertex_injective hh.1) (vertex_injective hh.2)

end Binary

open Binary

/-- Theorem 23. Every standard edge-list presentation gives a deterministic
binary algorithm with an explicit polynomial step count and a linear bit
bound per edge. The computed table is the same for all fault budgets. -/
theorem theorem23 (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (E : Route (Fin n)) (h : Presentation (Graph.ofSimpleGraph H) E) :
    let G := Graph.ofSimpleGraph H
    let m := H.edgeFinset.card
    let data := records vertexCode E
    let out := build data
    let r := normalize (value out.den) (out.eval E)
    Run data out (m * (2 * (n.log2 + 1)) + m * m + 4 * m + 2) ∧
    out.nums.length = m ∧ (∀ x y, H.Adj x y → 0 < 1 + r (x,y)) ∧
    (∀ f, ATW G f 1 r) ∧
    ∀ a ∈ E, ∃ b, (a,b) ∈ E.zip out.nums ∧ 1 + b.length + out.den.length ≤ 5 * m ∧
      r a = (value b : ℝ) / (value out.den : ℝ) ∧ r a.swap = -r a := by
  dsimp only
  rw [← h.size]
  obtain ⟨_,hc,hb,hp,hall,hrow⟩ := Binary.theorem23 _ _ h vertexCode
  refine ⟨fixed_width_time vertex_width E,hc,?_,fun f => (hall f).normalize hb,?_⟩
  · intro x y ha
    change 0 < perturbed 1 (normalize (value (construct vertexCode E).den)
      ((construct vertexCode E).eval E)) (x,y)
    rw [normalize_arc hb]
    exact div_pos (Int.cast_pos.mpr (hp ha)) (Int.cast_pos.mpr hb)
  · intro a ha
    obtain ⟨b,hmem,hbits,h₁,h₂⟩ := hrow a ha
    refine ⟨b,hmem,hbits,?_⟩
    unfold construct at h₁ h₂
    simp [normalize,h₁,h₂,neg_div]

end RestorableShortestPaths
