import OnlineReachabilityPreservers.TerraceGroup

/-! Average the local estimate over a partition. Count each vertex
once for each different class of incident paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {n p k : ℕ} {rows : Fin p → List (Fin n)} {C : Type*} [DecidableEq C]

def fiber (tag : Fin p → C) (c : C) := univ.filter fun i => tag i = c

def used (rows : Fin p → List (Fin n)) (tag : Fin p → C) (c : C) :=
  activeListVertices (fun i : fiber tag c => rows i.val)

def loadSum (rows : Fin p → List (Fin n)) (tag : Fin p → C) :=
  ∑ v, ((hits rows v).image tag).card

theorem support_sum (rows : Fin p → List (Fin n)) (tag : Fin p → C) :
    ∑ c ∈ univ.image tag, (used rows tag c).card = loadSum rows tag := by
  have eq (c : C) : used rows tag c =
      univ.filter fun v => c ∈ (hits rows v).image tag := by
    ext v
    simp only [used,activeListVertices,mem_biUnion,mem_univ,true_and,mem_filter,mem_image]
    constructor
    · rintro ⟨i,m⟩
      exact ⟨i.val,mem_occurrences.mpr m,(mem_filter.mp i.property).2⟩
    rintro ⟨i,m,h⟩
    have here := mem_occurrences.mp m
    exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,here⟩
  have sub (v : Fin n) : (hits rows v).image tag ⊆ univ.image tag :=
    image_mono tag (subset_univ _)
  simp_rw [eq,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub v)]

theorem combine (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (high : 8*max n p < mass rows)
    (tag : Fin p → C) (colors : C → ℕ)
    (pos : ∀ c ∈ univ.image tag, 0 < colors c)
    (low : ∀ c ∈ univ.image tag,
      (fiber tag c).card*(colors c-1)*(4*mass rows/p) ≤ ∑ i ∈ fiber tag c, (rows i).length)
    (cap : ∀ i, (rows i).length ≤ colors (tag i)*(4*mass rows/p))
    (cut : Fin p → List (Fin n)) (sub : ∀ i, (cut i).Sublist (rows i))
    (overlap : 48*mass rows*loadSum cut tag + 55*mass rows*n < 152*n*mass cut) : Result n p k (mass rows) := by
  by_contra fail
  have count (c : C) (hc : c ∈ univ.image tag) :
      152*n*p*(∑ i ∈ fiber tag c, (cut i).length) ≤
        48*mass rows*p*(used cut tag c).card + 39*mass rows*n*(fiber tag c).card +
          16*n*p*(∑ i ∈ fiber tag c, (rows i).length) := by
    by_contra! gain
    let selected (i : fiber tag c) := cut i.val
    have total : (∑ i, (selected i).length) = ∑ i ∈ fiber tag c, (cut i).length :=
      (fiber tag c).sum_coe_sort (fun i => (cut i).length)
    have legal : BridgeFree (SourceAudit.BeforeIn selected) k := by
      intro j limit
      have cf : BridgeFree (SourceAudit.BeforeIn cut) k :=
        free.split_list_vertices_any id (fun {i _ _} h => listBefore_of_sublist (ss i) (sub i) h)
      exact ⟨fun b => (cf limit).false
        (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
    apply fail
    apply group (S := ∑ i ∈ fiber tag c, (rows i).length) selected
      (fun i => (sub i.val).nodup (ss i.val)) legal hn hp (by omega) (by omega) _ _ _ (pos c hc)
    · rw [Fintype.card_coe]
      exact low c hc
    · intro i
      have h : tag i.val = c := (mem_filter.mp i.property).2
      exact (sub i.val).length_le.trans (by have l := cap i.val; rw [h] at l; exact l)
    · rw [Fintype.card_coe,total]
      exact gain
    · rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (Fintype.card_fin p)
    · rw [total]
      exact sum_le_sum fun i _ => (sub i).length_le
    · exact sum_le_sum_of_subset (subset_univ _)
  have sums (f : Fin p → ℕ) :
      ∑ c ∈ univ.image tag, ∑ i ∈ fiber tag c, f i = ∑ i, f i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩) _
  have num : (∑ c ∈ univ.image tag, (fiber tag c).card) = p := by
    simpa using sums (fun _ => 1)
  have h := sum_le_sum count
  rw [← mul_sum,sums,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,support_sum,num,sums] at h
  have endBound := Nat.mul_lt_mul_of_pos_left overlap hp
  unfold mass at *
  nlinarith only [endBound,h]

end OnlineReachabilityPreservers.Terrace
