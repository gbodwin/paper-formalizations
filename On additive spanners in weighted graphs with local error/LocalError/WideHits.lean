import LocalError.WideTape
namespace LocalError.Raised
open Finset Bernoulli Network SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ} {vs : List V}
theorem wide_singleTape (hd : vs.Nodup) (hv : vs.toFinset = univ)
    (A : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ A.card*k) :
    ∃ X ⊆ wide_passed V t k, (wide_passed V t k).card ≤ 5*X.card ∧
      ∀ f ∈ X, ¬ Disjoint A (wide_picked vs f) := by
  have hi := hit_step (firstProtected V (cut t k) (cap (Fintype.card V) t k)) (by decide) A ht hn (by omega)
  refine ⟨_,?_,fair (space_live k ht hn) (filter_subset _ _) _ hi _,?_⟩
  · exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)
  intro f hf
  obtain ⟨a,ha',he⟩ := event_mem.mp hf
  obtain ⟨hl,_,hs⟩ := wide_sample_spec vs hd hv k f
  rw [wide_picked,(hs a (hl.trans he)).2.2]
  exact (mem_filter.mp ha').2

theorem wide_bothTape (hd : vs.Nodup) (hv : vs.toFinset = univ)
    (A C : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*k)) (hc : t ≤ 2*(C.card*k)) :
    ∃ X ⊆ wide_passed V t k, (wide_passed V t k).card ≤ 25*X.card ∧
      ∀ f ∈ X, (¬ Disjoint A (wide_picked vs f)) ∧ ¬ Disjoint C (wide_picked vs f) := by
  have hi := joint_hit A C ht hn ha hc
  have sub : hits (hits (space V t k) (cut t k) A) (cut t k) C ⊆ space V t k :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨_,?_,fair (space_live k ht hn) sub _ hi _,?_⟩
  · exact biUnion_subset_biUnion_of_subset_left _ sub
  intro f hf
  obtain ⟨a,ha',he⟩ := event_mem.mp hf
  obtain ⟨hl,_,hs⟩ := wide_sample_spec vs hd hv k f
  rw [wide_picked,(hs a (hl.trans he)).2.2]
  exact ⟨(mem_filter.mp (mem_filter.mp ha').1).2,(mem_filter.mp ha').2⟩

theorem wide_passes (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k) :
    (wide_sampleTape vs k f).label.isSome = true ↔ f ∈ wide_passed V t k := by
  obtain ⟨he,_,hs⟩ := wide_sample_spec vs hd hv k f
  rw [wide_passed,event_mem,Option.isSome_iff_exists]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,(hs x hx).1,he.symm.trans hx⟩,
    fun ⟨x,_,hx⟩ => ⟨x,he.trans hx⟩⟩

def wide_completed (vs : List V) {d : ℕ} (f : PairTape V d) :=
  (wide_sampleTape vs (6*d) f.1).label.isSome && (wide_sampleTape vs 6 f.2).label.isSome

def wide_bill (vs : List V) {d : ℕ} (f : PairTape V d) :=
  operations (wide_sampleTape vs (6*d) f.1) + operations (wide_sampleTape vs 6 f.2)

theorem wide_pairPaid (hd : vs.Nodup) (hv : vs.toFinset = univ) {d : ℕ} (f : PairTape V d) :
    wide_bill vs f ≤ limit (Fintype.card V) d := by
  apply (Nat.add_le_add (raw_bill hd hv f.1) (raw_bill hd hv f.2)).trans
  exact le_of_eq (by unfold limit; ring)

def wide_stackBill (vs : List V) {d j : ℕ} (f : Stack V d j) :=
  ∑ i, ∑ l, wide_bill vs (f i l)

def wide_stackGraph (vs : List V) (K : Finset V → Finset V → Finset (Sym2 V))
    {d j : ℕ} (f : Stack V d j) :=
  univ.biUnion fun i => univ.biUnion fun l =>
    if wide_completed vs (f i l) then K (wide_picked vs (f i l).1) (wide_picked vs (f i l).2) else ∅

theorem wide_stackPaid (vs : List V) (hd : vs.Nodup) (hv : vs.toFinset = univ) {d j : ℕ}
    (f : Stack V d j) :
    wide_stackBill vs f ≤ j*(blocks*limit (Fintype.card V) d) := by
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun l _ => wide_pairPaid hd hv (f i l)))).trans
  simp

theorem wide_completedBound (d : ℕ) (hd : 0 < d) (hn : 0 < Fintype.card V) :
    Fintype.card (PairTape V d) ≤
      4*(wide_passed V (Fintype.card V) (6*d) ×ˢ wide_passed V (d*1) 6).card := by
  rw [Fintype.card_prod,card_product]
  apply (Nat.mul_le_mul (wide_halfPass (6*d) hn hn) (wide_halfPass 6 (Nat.mul_pos hd Nat.one_pos) hn)).trans
  exact le_of_eq (by ring)
end LocalError.Raised
