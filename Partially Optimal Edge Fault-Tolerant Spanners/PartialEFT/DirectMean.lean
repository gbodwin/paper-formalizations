import PartialEFT.Rate

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {m k f : ℕ}
  (H : Finset E) (B : Finset (E × E)) (A : Finset (Fin m))

def sampled (c : E → Fin m) := drawn A c H fun e => {e}
def pairsKept (c : E → Fin m) := drawn A c B fun z => {z.1,z.2}
def cleaned (c : E → Fin m) := sampled H A c \ (pairsKept B A c).image Prod.fst

theorem delete_charge (c : E → Fin m) :
    (sampled H A c).card ≤ (cleaned H B A c).card + (pairsKept B A c).card :=
  card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)

variable {G : Graph V E} (C : Finset (List E))

def remaining (D : Finset E) := C.filter fun p => ∀ d ∈ p, d ∈ D

/-- An exact path census for a graph restricted to D. -/
theorem remaining_iff (census : ∀ p, p ∈ C ↔ ∃ s t, G.Paths H B s t k p)
    {D : Finset E} (sub : D ⊆ H) (p : List E) :
    p ∈ remaining C D ↔ ∃ s t, G.Paths D B s t k p := by
  rw [remaining,mem_filter,census]
  constructor
  · rintro ⟨⟨s,t,h,l⟩,edges⟩
    exact ⟨s,t,{h with edges := edges},l⟩
  · rintro ⟨s,t,h,l⟩
    exact ⟨⟨s,t,{h with edges := fun d m => sub (h.edges d m)},l⟩,h.edges⟩

theorem census_le (c : E → Fin m) :
    (remaining C (cleaned H B A c)).card ≤ (drawn A c C List.toFinset).card := by
  apply card_le_card
  intro p i
  obtain ⟨h,d⟩ := mem_filter.mp i
  refine mem_filter.mpr ⟨h,fun e m => ?_⟩
  have v := (mem_sdiff.mp (d e (List.mem_toFinset.mp m))).1
  exact (mem_filter.mp v).2 _ (mem_singleton_self _)

variable [Fintype V]

/-- Pointwise version of the intermediate lemma for H'', with no density event. -/
theorem alpha_bound (hn : 0 < Fintype.card V) (hk : 0 < k)
    (census : ∀ p, p ∈ C ↔ ∃ s t, G.Paths H B s t k p) (c : E → Fin m) :
    (cleaned H B A c).card ≤ k*Fintype.card V + (remaining C (cleaned H B A c)).card := by
  apply G.lemma43_bound hn hk
  rintro p ⟨⟨s,t,w⟩,sub,n,alt,len⟩
  have col : ∀ d ∈ p, c d ∈ A := fun d hd =>
    (mem_filter.mp (mem_sdiff.mp (sub d hd)).1).2 _ (mem_singleton_self _)
  have free : Free B p := by
    intro e he d hd h
    apply (mem_sdiff.mp (sub e he)).2
    refine mem_image.mpr ⟨(e,d),mem_filter.mpr ⟨h,?_⟩,rfl⟩
    simp [col e he,col d hd]
  exact (remaining_iff H B C census
    (show cleaned H B A c ⊆ H from fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1) p).mpr
    ⟨s,t,⟨w,sub,n,free,alt⟩,len⟩

variable [Fintype E]

/-- With K = kn, |A| = 4K, m = |H|, the exact inclusion probability
is 4K/m. Expectation inequalities are multiplied by the coloring count. -/
theorem three_mean {K : ℕ} (hm : H.card = m) (pos : 0 < m)
    (rate : A.card = 4*K) (dense : 16*K*f ≤ m) (budget : B.card ≤ H.card*f)
    (distinct : ∀ z ∈ B, z.1 ≠ z.2) :
    (∑ c, (sampled H A c).card) = 4*K*m^Fintype.card E ∧
    (∑ c, (pairsKept B A c).card) ≤ K*m^Fintype.card E ∧
    3*K*m^Fintype.card E ≤ ∑ c, (cleaned H B A c).card := by
  have edgeMean : (∑ c, (sampled H A c).card) = 4*K*m^Fintype.card E := by
    have h := total_drawn A H (fun e => {e}) 1 (by simp)
    rw [hm,rate,pow_one,pow_one] at h
    apply Nat.eq_of_mul_eq_mul_right pos
    unfold sampled
    rw [h]
    ring
  have pairMean : (∑ c, (pairsKept B A c).card) ≤ K*m^Fintype.card E := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
    unfold pairsKept
    rw [total_drawn A B _ 2 (fun z h => by simp [distinct z h]),rate]
    rw [hm] at budget
    calc
      _ ≤ m*f*(4*K)^2*m^Fintype.card E :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ budget)
      _ = (16*K*f)*(K*m*m^Fintype.card E) := by ring
      _ ≤ m*(K*m*m^Fintype.card E) := Nat.mul_le_mul_right _ dense
      _ = _ := by ring
  refine ⟨edgeMean,pairMean,?_⟩
  have d := sum_le_sum (s := univ) fun c _ => delete_charge H B A c
  rw [sum_add_distrib,edgeMean] at d
  rw [mul_assoc] at d ⊢
  omega

theorem two_mean (hn : 0 < Fintype.card V) (hk : 0 < k)
    (census : ∀ p, p ∈ C ↔ ∃ s t, G.Paths H B s t k p)
    (lower : 3*(k*Fintype.card V)*m^Fintype.card E ≤ ∑ c, (cleaned H B A c).card) :
    2*(k*Fintype.card V)*m^Fintype.card E ≤ ∑ c, (remaining C (cleaned H B A c)).card := by
  have d := lower.trans (sum_le_sum fun c _ => alpha_bound H B A C hn hk census c)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    mul_comm (m^Fintype.card E),mul_assoc 3] at d
  rw [mul_assoc 2]
  omega

end PartialEFT.Graph
