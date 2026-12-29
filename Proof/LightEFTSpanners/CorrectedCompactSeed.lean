import LightEFTSpanners.CorrectedRationalFlow

/-! Compact flow formulation for the relative cut LP. Only one
commodity is active at a time in each capacity constraint. Flows
for distinct pairs do not share a budget. Every coefficient selecting
the type of pair is computable without a fractional-flow algorithm. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset ConnectivityCuts SeedRounding
variable {n : ℕ}

theorem capacity_sum (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (w : Sym2 (V n) → ℚ) (S : Finset (V n)) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, capQ G w u v = ∑ e ∈ edges G ↑S, w e := by
  unfold capQ
  rw [← sum_product',← sum_filter]
  apply sum_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact (mem_edges_pair _ _ _ _).mpr ⟨he,Or.inl ⟨ha,mem_compl.mp hb⟩⟩
  · rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy he
    obtain ⟨ha,_⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨_,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim ((mem_compl.mp hy) (h.1 ▸ ha))
  · rintro ⟨a,b⟩ he
    obtain ⟨hadj,hc⟩ := (mem_edges_pair _ _ _ _).mp he
    rcases hc with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_compl.mpr hb⟩,hadj⟩,rfl⟩
    · exact ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_compl.mpr ha⟩,hadj.symm⟩,Sym2.eq_swap⟩
  · exact fun _ _ => rfl

theorem shipment_iff (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (x : Sym2 (V n) → ℚ) (hx : ∀ e, 0 ≤ x e) (a b : V n) (k : ℕ) :
    (∃ y, Shipment G x a b k y) ↔
      ∀ S : Set (V n), a ∈ S → b ∉ S → (k:ℚ) ≤ ∑ e ∈ edges G S, x e := by
  refine ⟨?_,shipment_of_cuts G x a b k hx⟩
  rintro ⟨y,hy⟩ S ha hb
  classical
  have h := shipment_cut G x a b k hy S.toFinset (by simpa using ha) (by simpa using hb)
  rwa [capacity_sum,Set.coe_toFinset] at h

abbrev Commodities (n : ℕ) := V n → V n → V n → V n → ℚ

def PairConstraint (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (x : Sym2 (V n) → ℚ) (a b : V n) (y : V n → V n → ℚ) : Prop :=
  if G.Adj a b then
    if connected G a b k then Shipment G x a b k y
    else x s(a,b) = 1 ∧ ∀ i j, y i j = 0
  else ∀ i j, y i j = 0

def Compact (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (F : Finset (Sym2 (V n))) (x : Sym2 (V n) → ℚ) (y : Commodities n) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  ∀ a b, PairConstraint G k (fraction F x) a b (y a b)

theorem pair_system (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (x : Sym2 (V n) → ℚ) (hx : ∀ e, 0 ≤ x e) :
    Demand G k x ↔ ∃ y : Commodities n, ∀ a b, PairConstraint G k x a b (y a b) := by
  constructor
  · intro h
    have hi (a b : V n) : ∃ y, PairConstraint G k x a b y := by
      by_cases he : G.Adj a b
      · have hc := h a b he
        by_cases ht : connected G a b k = true
        · simp only [ht,ite_true] at hc
          obtain ⟨y,hy⟩ := (shipment_iff G x hx a b k).mpr hc
          exact ⟨y,by simpa only [PairConstraint,he,ht,ite_true] using hy⟩
        · rw [ite_eq_right ht] at hc
          exact ⟨fun _ _ => 0,by simp [PairConstraint,he,ht,hc]⟩
      · exact ⟨fun _ _ => 0,by simp [PairConstraint,he]⟩
    choose y hy using hi
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩ a b he
    have h := hy a b
    simp only [PairConstraint,he,ite_true] at h
    split
    · rename_i ht
      rw [ite_eq_left ht] at h
      exact (shipment_iff G x hx a b k).mp ⟨_,h⟩
    · rename_i ht
      rw [ite_eq_right ht] at h
      exact h.1

theorem compact_iff (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (F : Finset (Sym2 (V n))) (x : Sym2 (V n) → ℚ) :
    SeedRounding.Feasible (cuts G) k F x ↔ ∃ y, Compact G k F x y := by
  rw [feasible_demand]
  constructor
  · rintro ⟨hx,h⟩
    have hn : ∀ e, 0 ≤ fraction F x e := by
      intro e
      unfold fraction
      split
      · exact zero_le_one
      · exact (hx e).1
    obtain ⟨y,hy⟩ := (pair_system G k _ hn).mp h
    exact ⟨y,hx,hy⟩
  · rintro ⟨y,hx,hy⟩
    refine ⟨hx,(pair_system G k _ ?_).mpr ⟨y,hy⟩⟩
    intro e
    unfold fraction
    split
    · exact zero_le_one
    · exact (hx e).1

theorem variable_count (n : ℕ) :
    Fintype.card (Sym2 (V n) ⊕ (V n × V n × V n × V n)) ≤ n^2 + n^4 := by
  have h : Fintype.card (Sym2 (V n)) ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
      Fintype.card_le_of_surjective Sym2.mk.uncurry (Sym2.mk_surjective (α:=V n))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add h (by ring_nf; exact le_rfl)

end LightEFTSpanners.Flow
