import Spanning.RegularTransfer

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
variable {n : ℕ} {G : Graph (Vertex n)} {D C r : K}

open Classical in
theorem regular_three_whp (s : Simple G) (hn : 2 ≤ n) (p : Parameters G D C r) :
    let E := runs G ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊
    E.Nonempty ∧ n^22*(E.filter fun z => ¬guarantee3 G D C r z).card ≤ E.card := by
  classical
  intro E
  obtain ⟨cp,dp,rp,b,lo,hi⟩ := margins p
  obtain ⟨alive,t⟩ := three_whp s hn dp cp rp b lo hi
  refine ⟨alive,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t⟩
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun h => no (translate3 p h)⟩

open Classical in
theorem regular_five_whp (s : Simple G) (hn : 2 ≤ n) (p : Parameters G D C r) :
    let E := runs G ⌈D⌉₊ ⌈C⌉₊ ⌈r⌉₊
    E.Nonempty ∧ n^22*(E.filter fun z => ¬guarantee5 G D C r z).card ≤ E.card := by
  classical
  intro E
  obtain ⟨cp,dp,rp,b,lo,hi⟩ := margins p
  obtain ⟨alive,t⟩ := five_whp s hn dp cp rp b lo hi
  refine ⟨alive,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t⟩
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun h => no (translate5 p h)⟩

end Spanning.Regular
