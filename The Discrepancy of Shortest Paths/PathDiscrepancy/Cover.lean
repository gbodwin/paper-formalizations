import PathDiscrepancy.Alternation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! v4 pp. 16–17. The greedy cover for vertex coloring works on any fixed
restriction of the ground set, with arbitrary positive integer threshold. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*} [DecidableEq V]

def retain (Y : Finset V) (p : List V) : List V := p.filter (fun x => decide (x ∈ Y))

theorem retain_toFinset (Y : Finset V) (p : List V) :
    (retain Y p).toFinset = Y ∩ p.toFinset := by
  ext x
  simp [retain, and_comm]

theorem retain_comm (Y Z : Finset V) (p : List V) :
    retain Y (retain Z p) = retain Z (retain Y p) := by
  simp only [retain, List.filter_filter, Bool.and_comm]

theorem retain_infix (Y : Finset V) {p q : List V} (h : p <:+: q) :
    retain Y p <:+: retain Y q := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨retain Y a, retain Y b, by simp [retain, List.filter_append, ← e]⟩

/-- The undirected contiguous-intersection property of Definition 3.1.
The vertex analysis needs no further order constraint on the other path. -/
structure Contiguous (P : Finset (List V)) : Prop where
  simple : ∀ p ∈ P, p.Nodup
  segment : ∀ p ∈ P, ∀ q ∈ P, retain q.toFinset p <:+: p

def occupied (C : Finset (List V)) := C.biUnion List.toFinset

structure Cover (P : Finset (List V)) (Y : Finset V) (k : ℕ)
    (C : Finset (List V)) : Prop where
  blocks : ∀ b ∈ C, ∃ p ∈ P, ∃ Z ⊆ Y, Z ⊆ p.toFinset ∧ Z.card = k ∧ b = retain Z p
  disjoint : (C : Set (List V)).PairwiseDisjoint List.toFinset
  remainder : ∀ p ∈ P, ((Y ∩ p.toFinset) \ occupied C).card < k

variable {P C : Finset (List V)} {Y : Finset V} {k : ℕ}

theorem Cover.inside (h : Cover P Y k C) : occupied C ⊆ Y := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
  obtain ⟨p, _, Z, hZ, _, _, rfl⟩ := h.blocks b hb
  rw [retain_toFinset] at hxb
  exact hZ (mem_inter.mp hxb).1

/-- Greedy run to exhaustion. Extract k uncovered vertices from one eligible row
and recurse after removing just those vertices from availability. -/
theorem greedy (P : Finset (List V)) (Y : Finset V) (k : ℕ) (pos : 0 < k) :
    ∃ C, Cover P Y k C := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases done : ∀ p ∈ P, (Y ∩ p.toFinset).card < k
    · exact ⟨∅, by constructor <;> simp [occupied]; exact done⟩
    push Not at done
    obtain ⟨p, hp, hsize⟩ := done
    obtain ⟨Z, sub, hz⟩ := exists_subset_card_eq hsize
    have zy : Z ⊆ Y := sub.trans inter_subset_left
    have zp : Z ⊆ p.toFinset := sub.trans inter_subset_right
    have strict : Y \ Z ⊂ Y := by
      obtain ⟨x, hx⟩ := card_pos.mp (hz.symm ▸ pos)
      exact ⟨sdiff_subset, fun bad => (mem_sdiff.mp (bad (zy hx))).2 hx⟩
    obtain ⟨C, hC⟩ := ih _ strict
    let b := retain Z p
    have be : b.toFinset = Z := by unfold b; rw [retain_toFinset, inter_eq_left.mpr zp]
    have fresh : ∀ a ∈ C, Disjoint b.toFinset a.toFinset := by
      intro a ha
      rw [be, disjoint_left]
      intro x hx hxa
      exact (mem_sdiff.mp (hC.inside (mem_biUnion.mpr ⟨a,ha,hxa⟩))).2 hx
    refine ⟨insert b C, ?_, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨p,hp,Z,zy,zp,hz,rfl⟩
      obtain ⟨r,hr,W,hw,wr,wn,e⟩ := hC.blocks _ ha
      exact ⟨r,hr,W,hw.trans sdiff_subset,wr,wn,e⟩
    · intro a ha d hd ne
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hd with rfl | hd
      · exact False.elim (ne rfl)
      · exact fresh _ hd
      · exact (fresh _ ha).symm
      · exact hC.disjoint ha hd ne
    · intro r hr
      apply lt_of_le_of_lt _ (hC.remainder r hr)
      apply card_le_card
      rw [occupied, biUnion_insert, be]
      intro x hx
      simp only [occupied, mem_sdiff, mem_inter, mem_union] at *
      grind

theorem Cover.lengths (h : Cover P Y k C) (hc : Contiguous P) (b : List V) (hb : b ∈ C) :
    b.Nodup ∧ b.length = k := by
  obtain ⟨p, hp, Z, _, sub, sz, rfl⟩ := h.blocks b hb
  have nd : (retain Z p).Nodup := (hc.simple _ hp).filter _
  exact ⟨nd, by rw [← List.toFinset_card_of_nodup nd, retain_toFinset, inter_eq_left.mpr sub, sz]⟩

theorem Cover.count (h : Cover P Y k C) : C.card * k ≤ Y.card := by
  apply le_trans _ (card_le_card h.inside)
  rw [occupied, card_biUnion h.disjoint]
  calc
    _ = ∑ _b ∈ C, k := by simp
    _ ≤ _ := by
      refine le_of_eq (sum_congr rfl fun b hb => ?_)
      obtain ⟨p, _, Z, _, sub, sz, rfl⟩ := h.blocks b hb
      rw [retain_toFinset, inter_eq_left.mpr sub, sz]

theorem Cover.segment (h : Cover P Y k C) (hc : Contiguous P)
    (b : List V) (hb : b ∈ C) (q : List V) (hq : q ∈ P) :
    retain q.toFinset b <:+: b := by
  obtain ⟨p, hp, Z, _, _, _, rfl⟩ := h.blocks b hb
  rw [retain_comm]
  exact retain_infix Z (hc.segment _ hp _ hq)

/-- Proposition 5.4 on each actual cover block, counting the two phase choices. -/
theorem Cover.phase (h : Cover P Y k C) (hc : Contiguous P)
    (b : List V) (hb : b ∈ C) (q : List V) (hq : q ∈ P)
    (c : V → Bool) (ha : alternating c b) :
    let t := retain q.toFinset b
    |score c t| ≤ 1 ∧ (score c t = 0 ↔ t.length % 2 = 0) ∧
    ([score c t, score (fun v => !c v) t].count (-1)) =
      [score c t, score (fun v => !c v) t].count 1 := by
  have seg := h.segment hc b hb q hq
  have bound := alternatingBound c _ (List.IsChain.infix ha seg)
  exact ⟨bound.1, bound.2, symmetricPhase _ _⟩

end PathDiscrepancy
