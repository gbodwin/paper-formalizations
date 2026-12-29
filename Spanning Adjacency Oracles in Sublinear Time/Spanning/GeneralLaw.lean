import Spanning.ScanFiveBound

namespace Spanning.Scan
open Finset Color Multi
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G : Graph (Vertex n)} {r : K}

open Classical in
theorem lemma_4_4 (s : Simple G) (hn : 2 ≤ n) (rp : 0 < r) :
    let E := tapes G .three ⌈r⌉₊
    let L := (Nat.clog 2 n : K)
    let δ := (delta G hn (base .three n) : K)
    E.Nonempty ∧ n^95*(E.filter fun z =>
      let H := answerAt G hn .three ⌈r⌉₊ z.1 z.2
      ¬(Spanner G H 3 ∧ (H.card : K) ≤ 4*(n:K)^2/δ+
      (L+1)*(2001*(n:K)^2*L/δ + 1000*(n:K)^2*L/r))).card ≤ E.card := by
  classical
  intro E L δ
  have t := random_orders s hn .three ⌈r⌉₊
  refine ⟨t.1,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t.2⟩
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun h => no (degree_three rp h)⟩

open Classical in
theorem lemma_5_6 (s : Simple G) (hn : 2 ≤ n) (rp : 0 < r) :
    let E := tapes G .five ⌈r⌉₊
    let L := (Nat.clog 2 n : K)
    let δ := (delta G hn (base .five n) : K)
    E.Nonempty ∧ n^95*(E.filter fun z =>
      let H := answerAt G hn .five ⌈r⌉₊ z.1 z.2
      ¬(Spanner G H 5 ∧ (H.card : K) ≤ 4*(n:K)^2/δ^2+
      (L+1)*(n+4000000*(n:K)^2*L^2/δ^2 + 2000000*(n:K)^2*L^2/(r*δ)))).card ≤ E.card := by
  classical
  intro E L δ
  have t := random_orders s hn .five ⌈r⌉₊
  refine ⟨t.1,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t.2⟩
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun h => no (degree_five rp h)⟩

end Spanning.Scan
