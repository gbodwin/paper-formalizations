import Unlayered.Mass

namespace Unlayered.Product.Config
open SimpleGraph Finset Grid
open scoped Classical
noncomputable section
variable (C : Config)

def present (a : C.Demand) (H : SimpleGraph C.Node) :=
  (range (len C.ho a)).filter (fun i => C.block a i ⊆ edges H)

def absent (a : C.Demand) (H : SimpleGraph C.Node) :=
  (range (len C.ho a)).filter (fun i => ¬ C.block a i ⊆ edges H)

theorem retained (a : C.Demand) (H : SimpleGraph C.Node) :
    (C.present a H).card * len C.hi (C.label a) ≤ (C.innerEdges a ∩ edges H).card := by
  have hs : C.present a H ⊆ range (len C.ho a) := filter_subset _ _
  have hd : (C.present a H : Set ℕ).PairwiseDisjoint (C.block a) := (C.block_disjoint a).subset hs
  have he : (C.present a H).biUnion (C.block a) ⊆ C.innerEdges a ∩ edges H := by
    apply biUnion_subset.mpr
    intro i hi e he
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,ha,he⟩,hb he⟩
  have hh := card_le_card he
  rw [card_biUnion hd, sum_const_nat (fun i hi => C.block_card a (mem_range.mp (hs hi)))] at hh
  exact hh

theorem many_absent (H : SimpleGraph C.Node) (hs : 2*(edges H).card < C.mass) :
    ∃ a : C.Demand, len C.ho a < 2*(C.absent a H).card := by
  let T (a : C.Demand) := C.innerEdges a ∩ edges H
  have hd : ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint T := by
    intro i hi j hj he
    exact Disjoint.mono inter_subset_left inter_subset_left (C.route_disjoint hi hj he)
  have hh := card_le_card (show univ.biUnion T ⊆ edges H from
    biUnion_subset.mpr (fun _ _ => inter_subset_right))
  rw [card_biUnion hd] at hh
  have hf : ∃ a ∈ (univ : Finset C.Demand), 2*(T a).card < (C.innerEdges a).card := by
    by_contra! ht
    have he := sum_le_sum ht
    rw [← Finset.mul_sum] at he
    exact hs.not_ge (he.trans (Nat.mul_le_mul_left 2 hh))
  obtain ⟨a,_,he⟩ := hf
  have ha := (Nat.mul_le_mul_left 2 (C.retained a H)).trans_lt he
  rw [← mul_assoc,C.route_card] at ha
  have hk := Nat.lt_of_mul_lt_mul_right ha
  have hcount : (C.present a H).card + (C.absent a H).card = (range (len C.ho a)).card :=
    card_filter_add_card_filter_not ..
  rw [card_range] at hcount
  exact ⟨a, by omega⟩

abbrev innerGraph := graph C.iw C.ih C.ri C.inner
abbrev LocalWalk (a : C.Demand) := C.innerGraph.Walk (C.input a) (C.output a)

def InCopy (a : C.Demand) (i : ℕ) (q : C.LocalWalk a) (H : SimpleGraph C.Node) :=
  ∀ e ∈ q.edges, Sym2.map (C.inside (C.loc a i)) e ∈ edges H

theorem copy_penalty (a : C.Demand) {i : ℕ} {q : C.LocalWalk a} {H : SimpleGraph C.Node}
    (hq : C.InCopy a i q H) :
    len C.hi (C.label a) + (if C.block a i ⊆ edges H then 0 else 1) ≤ q.length := by
  by_cases hl : q.length ≤ len C.hi (C.label a)
  · have hs := (spec C.hi (C.label a)).choose_spec
    have he : q = walk C.hi (C.label a) := hs.2.2.2.2.2.2.2 q hl
    have hmem : C.block a i ⊆ edges H := by
      intro e h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have h₁ : edge C.hi (C.label a) j ∈ q.edges := by
        have h₂ : edge C.hi (C.label a) j ∈ (walk C.hi (C.label a)).edges.toFinset := by
          rw [walk_edge_set]
          exact mem_image.mpr ⟨j,hj,rfl⟩
        rw [he]
        exact List.mem_toFinset.mp h₂
      exact hq _ h₁
    rw [ite_eq_left hmem,add_zero,he]
    exact hs.2.1.ge
  · split <;> omega

def reference (a : C.Demand) := len C.ho a * (len C.hi (C.label a) + (C.m+1))

/-- Affordable inner walks with embedded edges in H for each canonical copy.
The length budget includes the full cost of the canonical extensions. -/
def Aligned (a : C.Demand) (H : SimpleGraph C.Node) (n : ℕ) :=
  ∃ f : ℕ → C.LocalWalk a, (∀ i < len C.ho a, C.InCopy a i (f i) H) ∧
    (∑ i ∈ range (len C.ho a), (f i).length) + len C.ho a * (C.m+1) ≤ n

theorem aligned_gap (a : C.Demand) (H : SimpleGraph C.Node) {n : ℕ}
    (h : C.Aligned a H n) : C.reference a + (C.absent a H).card ≤ n := by
  obtain ⟨f,hf,hc⟩ := h
  have hh := sum_le_sum fun i hi => C.copy_penalty a (hf i (mem_range.mp hi))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range] at hh
  have hm : (C.absent a H).card = ∑ i ∈ range (len C.ho a),
      if C.block a i ⊆ edges H then 0 else 1 := by
    unfold absent
    rw [card_eq_sum_ones,sum_filter]
    simp
  rw [reference,mul_add,hm]
  omega

/-- Concrete product reduction. Prices.short below the product layer proves that
every sufficiently short simple path admits the stated alignment. -/
theorem product_gap {gap : ℕ}
    (hcopies : ∀ a : C.Demand, 2*gap ≤ len C.ho a)
    (hshort : ∀ (H : SimpleGraph C.Node), H ≤ C.product → ∀ a : C.Demand,
      ∀ q : H.Walk (C.pair a).1 (C.pair a).2, q.IsPath →
        q.length < C.reference a + gap → C.Aligned a H q.length)
    (H : SimpleGraph C.Node) (hH : H ≤ C.product) (hs : 2*(edges H).card < C.mass) :
    ∃ p ∈ C.demands, C.product.Reachable p.1 p.2 ∧
      C.product.edist p.1 p.2 + gap ≤ H.edist p.1 p.2 := by
  obtain ⟨a,ha⟩ := C.many_absent H hs
  obtain ⟨p,hp⟩ := C.canonical a
  change p.length = C.reference a at hp
  refine ⟨C.pair a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,⟨p⟩,lower_edist p gap ?_⟩
  intro w
  have hr : H.Reachable (C.pair a).1 (C.pair a).2 := ⟨w⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  apply le_trans _ (hq.le.trans (dist_le w))
  rw [hp]
  by_contra! ht
  have hh := C.aligned_gap a H (hshort H hH a q (q.isPath_of_length_eq_dist hq) ht)
  have := hcopies a
  omega
end
end Unlayered.Product.Config
