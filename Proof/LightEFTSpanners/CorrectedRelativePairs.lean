import LightEFTSpanners.CorrectedFlowPreserver

/-! Reduce the full relative cut relaxation to a list of endpoint
requirements. Classification depends only on the original unweighted
network. Edges in small cuts are fixed. Every remaining endpoint pair
has an ordinary demand k. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset SeedRounding ConnectivityCuts
variable {n k : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]

def Demand (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (x : Sym2 (V n) → ℚ) : Prop :=
  ∀ a b, G.Adj a b →
    if connected G a b k then
      ∀ S : Set (V n), a ∈ S → b ∉ S → (k:ℚ) ≤ ∑ e ∈ edges G S, x e
    else x s(a,b) = 1

attribute [local instance] Classical.propDecidable
variable {x : Sym2 (V n) → ℚ}

theorem forced {a b : V n} (he : G.Adj a b) (hl : connected G a b k ≠ true)
    (hx : ∀ e, x e ≤ 1)
    (hc : ∀ S : Set (V n), (min k (edges G S).card : ℕ) ≤ ∑ e ∈ edges G S, x e) :
    x s(a,b) = 1 := by
  have hn := mt (connected_iff G a b k).mpr hl
  rw [edgeReachable_iff_cut_lower] at hn
  push Not at hn
  obtain ⟨S,ha,hb,hs⟩ := hn
  have hem := (mem_edges_pair G S a b).mpr ⟨he,Or.inl ⟨ha,hb⟩⟩
  apply le_antisymm (hx _)
  by_contra! ht
  have hlt : ∑ e ∈ edges G S, x e < ∑ _e ∈ edges G S, (1:ℚ) :=
    sum_lt_sum (fun e _ => hx e) ⟨_,hem,ht⟩
  have hh := hc S
  rw [min_eq_right hs.le] at hh
  simp only [sum_const,nsmul_eq_mul,mul_one] at hlt
  exact not_lt_of_ge hh hlt

theorem demand_iff (hx : ∀ e, x e ≤ 1) :
    Demand G k x ↔
    ∀ S : Set (V n), (min k (edges G S).card : ℕ) ≤ ∑ e ∈ edges G S, x e := by
  constructor
  · intro h S
    by_cases hp : ∃ e ∈ edges G S, x e ≠ 1
    · obtain ⟨⟨u,v⟩,hm,hn⟩ := hp
      obtain ⟨he,hcross⟩ := (mem_edges_pair G S u v).mp hm
      have hdir : ∀ a b, G.Adj a b → a ∈ S → b ∉ S → x s(a,b) ≠ 1 →
          (k:ℚ) ≤ ∑ e ∈ edges G S, x e := by
        intro a b hab ha hb hne
        have hh := h a b hab
        split at hh
        · exact hh S ha hb
        · exact False.elim (hne hh)
      apply le_trans (Nat.cast_le.mpr (min_le_left _ _))
      rcases hcross with ⟨hu,hv⟩ | ⟨hv,hu⟩
      · exact hdir _ _ he hu hv hn
      · exact hdir _ _ he.symm hv hu (by rwa [Sym2.eq_swap])
    · push Not at hp
      rw [sum_congr rfl hp,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (min_le_right _ _)
  · intro hc a b he
    split
    · rename_i hh
      intro S ha hb
      have hmin := edgeReachable_le_cut G S ((connected_iff G a b k).mp hh) ha hb
      simpa only [min_eq_left hmin] using hc S
    · exact forced he ‹_› hx hc

theorem feasible_demand (G : SimpleGraph (V n)) [DecidableRel G.Adj]
    (k : ℕ) (F : Finset (Sym2 (V n))) (x : Sym2 (V n) → ℚ) :
    SeedRounding.Feasible (cuts G) k F x ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ Demand G k (fraction F x) := by
  apply and_congr_right
  intro h
  have hx (e) : fraction F x e ≤ 1 := by
    unfold fraction
    split
    · exact le_rfl
    · exact (h e).2
  rw [demand_iff hx]
  exact ⟨fun hs S => hs _ ⟨S,rfl⟩, by rintro hs _ ⟨S,rfl⟩; exact hs S⟩

end LightEFTSpanners.Flow
