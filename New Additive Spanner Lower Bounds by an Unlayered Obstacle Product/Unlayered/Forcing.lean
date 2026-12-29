import Unlayered.Accounting
import Unlayered.Spanners

/-! Finite counting argument for the inner edges of the product. -/
namespace Unlayered.Forcing
open Finset SimpleGraph
noncomputable section
variable {n : ℕ}

structure Segment (n : ℕ) where
  inside : Graph n
  s : Fin n
  t : Fin n
  path : inside.Walk s t
  unique : ∀ q : inside.Walk s t, q.length ≤ path.length → q = path

def Segment.block (a : Segment n) := a.path.edges.toFinset

def Segment.Through (a : Segment n) (H : Graph n) (l : ℕ) :=
  ∃ q : a.inside.Walk a.s a.t, q.length = l ∧ q.edges.toFinset ⊆ edges H

theorem Segment.penalty {a : Segment n} {H : Graph n} {l : ℕ} (h : a.Through H l) :
    a.path.length + (if a.block ⊆ edges H then 0 else 1) ≤ l := by
  obtain ⟨q, rfl, hq⟩ := h
  by_cases hle : q.length ≤ a.path.length
  · rw [a.unique q hle] at hq ⊢
    change a.block ⊆ edges H at hq
    simp [hq]
  · split <;> omega

def DetourData (ref len gap : ℕ) : Prop :=
  ∃ (l m : ℕ) (d cost φ : ℕ → ℝ) (q : ℕ → ℕ) (B : ℝ),
    (∑ i ∈ range l, cost i) = len ∧ (ref : ℝ) = m*B ∧
    (∑ i ∈ range l, d i) = m ∧ φ l = φ 0 ∧ (gap : ℝ) ≤ B ∧
    (∀ i ∈ range l, Accounting.Good B (d i) (cost i) (φ (i+1)-φ i) (q i) ∨
      gap ≤ Accounting.amortized B (d i) (cost i) (φ (i+1)-φ i)) ∧
    (∃ i ∈ range l, d i < (q i : ℝ) ∨
      gap ≤ Accounting.amortized B (d i) (cost i) (φ (i+1)-φ i))

theorem detour_gap {ref len gap : ℕ} (h : DetourData ref len gap) : ref + gap ≤ len := by
  obtain ⟨l,m,d,cost,φ,q,B,hc,hr,hd,hφ,hb,hg,he⟩ := h
  have hh := Accounting.detour hd hφ (Nat.cast_nonneg gap) hb hg he
  rw [hc,← hr] at hh
  exact_mod_cast hh

structure Route (G : Graph n) (p : Fin n × Fin n) where
  path : G.Walk p.1 p.2
  copies : Finset ℕ
  segment : ℕ → Segment n
  other : ℕ
  k : ℕ
  equal : ∀ i ∈ copies, (segment i).block.card = k
  disjoint : (copies : Set ℕ).PairwiseDisjoint (fun i => (segment i).block)
  length : path.length = other + ∑ i ∈ copies, (segment i).path.length

variable {G H : Graph n} {p : Fin n × Fin n}

namespace Route
def blocks (R : Route G p) := R.copies.biUnion fun i => (R.segment i).block
def kept (R : Route G p) (H : Graph n) :=
  R.copies.filter fun i => (R.segment i).block ⊆ edges H
def missing (R : Route G p) (H : Graph n) :=
  R.copies.filter fun i => ¬ (R.segment i).block ⊆ edges H

def aligned (R : Route G p) (H : Graph n) (len : ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i ∈ R.copies, (R.segment i).Through H (f i)) ∧
    R.other + ∑ i ∈ R.copies, f i ≤ len

theorem aligned_gap {R : Route G p} {len : ℕ} (h : R.aligned H len) :
    R.path.length + (R.missing H).card ≤ len := by
  obtain ⟨f,hf,h⟩ := h
  have hh := sum_le_sum fun i hi => Segment.penalty (hf i hi)
  rw [sum_add_distrib] at hh
  have hm : (R.missing H).card = ∑ i ∈ R.copies,
      if (R.segment i).block ⊆ edges H then 0 else 1 := by
    unfold missing
    rw [card_eq_sum_ones, sum_filter]
    simp
  rw [R.length, hm]
  omega

theorem total (R : Route G p) : R.blocks.card = R.copies.card * R.k := by
  rw [blocks, card_biUnion R.disjoint]
  exact sum_const_nat R.equal

theorem retained (R : Route G p) (H : Graph n) :
    (R.kept H).card * R.k ≤ (R.blocks ∩ edges H).card := by
  have hs : R.kept H ⊆ R.copies := filter_subset _ _
  have hd : (R.kept H : Set ℕ).PairwiseDisjoint (fun i => (R.segment i).block) :=
    R.disjoint.subset hs
  have he : (R.kept H).biUnion (fun i => (R.segment i).block) ⊆ R.blocks ∩ edges H := by
    apply biUnion_subset.mpr
    intro i hi e he
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,ha,he⟩,hb he⟩
  have hh := card_le_card he
  rw [card_biUnion hd, sum_const_nat (fun i hi => R.equal i (hs hi))] at hh
  exact hh

theorem many_missing (R : Route G p) (H : Graph n)
    (he : 2 * (R.blocks ∩ edges H).card < R.blocks.card) :
    R.copies.card < 2 * (R.missing H).card := by
  have h := Nat.mul_le_mul_left 2 (R.retained H)
  rw [R.total] at he
  rw [← mul_assoc] at h
  have hk := Nat.lt_of_mul_lt_mul_right (h.trans_lt he)
  have hc : (R.kept H).card + (R.missing H).card = R.copies.card :=
    card_filter_add_card_filter_not ..
  omega
end Route

structure Family (G : Graph n) (P : Finset (Fin n × Fin n)) (gap : ℕ) where
  route : ∀ p, p ∈ P → Route G p
  disjoint : (P.attach : Set {p // p ∈ P}).PairwiseDisjoint
    (fun p => (route p.val p.property).blocks)
  many : ∀ p hp, 2*gap ≤ (route p hp).copies.card
  split : ∀ p hp (H : Graph n), H ≤ G → ∀ q : H.Walk p.1 p.2, q.IsPath →
    DetourData (route p hp).path.length q.length gap ∨ (route p hp).aligned H q.length

variable {P : Finset (Fin n × Fin n)} {gap : ℕ}

/-- Aggregation for Theorems 5 and 6, including the disconnected case. -/
theorem forcing (F : Family G P gap) (budget : ℕ)
    (mass : 2*(budget*n) < ∑ p ∈ P.attach, (F.route p.val p.property).blocks.card) :
    Hard G P budget gap := by
  intro H hsub hsize
  let R (p : {p // p ∈ P}) := F.route p.val p.property
  let T (p : {p // p ∈ P}) := (R p).blocks ∩ edges H
  have hd : (P.attach : Set {p // p ∈ P}).PairwiseDisjoint T := by
    intro i hi j hj hne
    exact Disjoint.mono inter_subset_left inter_subset_left (F.disjoint hi hj hne)
  have hs : P.attach.biUnion T ⊆ edges H :=
    biUnion_subset.mpr (fun _ _ => inter_subset_right)
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  have hf : ∃ p ∈ P.attach, 2 * (T p).card < (R p).blocks.card := by
    by_contra! h
    have hsum := sum_le_sum h
    rw [← Finset.mul_sum] at hsum
    exact mass.not_ge (hsum.trans (Nat.mul_le_mul_left 2 (hh.trans hsize)))
  obtain ⟨p,_,he⟩ := hf
  have hmiss := (R p).many_missing H he
  have hm : 2*gap ≤ (R p).copies.card := F.many _ _
  refine ⟨p.val,p.property,⟨(R p).path⟩,lower_edist (R p).path gap ?_⟩
  intro w
  have hr : H.Reachable p.val.1 p.val.2 := ⟨w⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  apply le_trans _ (hq.le.trans (SimpleGraph.dist_le w))
  rcases F.split p.val p.property H hsub q (q.isPath_of_length_eq_dist hq) with h|h
  · exact detour_gap h
  · have ha : (R p).path.length + ((R p).missing H).card ≤ q.length := Route.aligned_gap h
    exact le_trans (Nat.add_le_add_left (by omega) _) ha

end
end Unlayered.Forcing
