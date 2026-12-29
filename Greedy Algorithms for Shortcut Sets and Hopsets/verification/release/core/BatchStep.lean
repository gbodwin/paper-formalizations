import BatchSupport
set_option synthInstance.maxSize 512
namespace GreedyShortcuts.Batch
open Finset DirectedPaths GraphGreedy
variable {k m : ℕ} {H : State k}

def late (m : ℕ) (H : State k) : Prop :=
  ∀ e ∈ H, ∃ i : ℕ, m ≤ i ∧ tag e.2 = .inl i

def outside (m : ℕ) (H : State k) : Prop :=
  ∀ e ∈ candidates (graph k), e ∉ allPairs k m → price H e = 0

theorem first : outside k (∅ : State k) := by
  intro e he hn
  have hr := ((mem_candidates _ _).mp he).2
  apply (contribution_eq_zero _ _).mpr
  refine (hopDist_mono (G:=graph k) (H:=augment (graph k) ∅) (by simp [augment]) hr).trans ?_
  by_contra! h
  obtain ⟨s,b,hs,hb⟩ := exact_pair hr h
  apply hn
  exact mem_image.mpr ⟨(s,b),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,(near s k).mpr s.isLt⟩,mem_univ _⟩,
    Prod.ext hs.symm hb.symm⟩

theorem untouched (hl : late m H) (s : Src k) (hs : group s < m) (b : Bool) :
    ∀ e ∈ H, misses e.2 s b := by
  intro e he
  obtain ⟨i,hi,h⟩ := hl e he
  simp [misses,h,show i ≠ group s by omega]

theorem next_outside (h : outside (m+1) H) (hi : m < k) :
    outside m (insert (jump ⟨m,hi⟩) H) := by
  intro e he hn
  apply (contribution_eq_zero _ _).mpr
  by_cases hp : e ∈ allPairs k (m+1)
  · obtain ⟨⟨s,b⟩,hs,rfl⟩ := mem_image.mp hp
    have hh : group s < m+1 := (mem_filter.mp (mem_product.mp hs).1).2
    have ht : ¬ group s < m := fun ht => hn (mem_image.mpr ⟨(s,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,mem_univ _⟩,rfl⟩)
    exact repaired s b ⟨m,hi⟩ (by dsimp; omega) H
  · exact (hopDist_augment_antitone _ (subset_insert _ _) ((mem_candidates _ _).mp he).2).trans
      ((contribution_eq_zero _ _).mp (h _ he hp))

def budget (k m : ℕ) := (2^m-1)*2*endRank k

theorem cost_exact (hi : m ≤ k) (hH : H ⊆ candidates (graph k)) (hl : late m H) :
    budget k m + ∑ e ∈ candidates (graph k) \ allPairs k m, price H e =
      potential (graph k) (beta k) H := by
  have hz : (∑ e ∈ allPairs k m, price H e) = budget k m := by
    have hs : (allPairs k m).card = (2^m-1)*2 := by
      simp [allPairs,rect_count,live_count m hi]
    rw [budget,← hs,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro e he
    obtain ⟨⟨s,b⟩,hp,rfl⟩ := mem_image.mp he
    exact unhit H hH s b (untouched hl s (mem_filter.mp (mem_product.mp hp).1).2 b)
  rw [← hz,add_comm]
  exact sum_sdiff (rect_legal _ _)

theorem force (hi : m < k) (hH : H ⊆ candidates (graph k)) (hl : late (m+1) H)
    (ho : outside (m+1) H) (e : Pair k) (he : e ∈ candidates (graph k))
    (best : ∀ f ∈ candidates (graph k), potential (graph k) (beta k) (insert e H) ≤
      potential (graph k) (beta k) (insert f H)) :
    tag e.2 = .inl m ∧ late m (insert e H) ∧ outside m (insert e H) := by
  let i : Fin k := ⟨m,hi⟩
  have hJ := insert_subset (jump_mem i) hH
  have hE := insert_subset he hH
  have hlate {f : Pair k} (hf : tag f.2 = .inl m) : late m (insert f H) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨m,le_rfl,hf⟩
    obtain ⟨j,hj,h⟩ := hl a ha
    exact ⟨j,by omega,h⟩
  have hx := cost_exact hi.le hJ (hlate (f:=jump i) rfl)
  have hz : (∑ a ∈ candidates (graph k) \ allPairs k m, price (insert (jump i) H) a) = 0 :=
    sum_eq_zero (fun a ha => next_outside ho hi _ (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2)
  rw [hz,add_zero] at hx
  have hb := best _ (jump_mem i)
  rw [← hx] at hb
  have htag : tag e.2 = .inl m := by
    have hpos : 0 < endRank k := by unfold endRank; omega
    by_contra hne
    cases ht : tag e.2 with
    | inr b =>
      have hh := survives _ hE (live k (m+1)) {!b} (by
        intro s hs c hc a ha
        rcases mem_insert.mp ha with rfl | ha
        · have hc' : c = !b := mem_singleton.mp hc
          simp [misses,ht,hc']
        exact untouched hl s (mem_filter.mp hs).2 c _ ha)
      rw [live_count _ hi,card_singleton,mul_one] at hh
      exact (Nat.not_lt_of_le (hh.trans hb))
        (Nat.mul_lt_mul_of_pos_right (by rw [pow_succ]; have := Nat.two_pow_pos m; omega : (2^m-1)*2 < 2^(m+1)-1) hpos)
    | inl j =>
      have hne' : j ≠ m := by grind
      let X := live k (m+1) \ live k m
      have hsub : live k m ⊆ live k (m+1) := fun s hs =>
        mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_lt (mem_filter.mp hs).2⟩
      have hh := survives _ hE X univ (by
        intro s hs c _ a ha
        have hs1 : group s < m+1 := (mem_filter.mp (mem_sdiff.mp hs).1).2
        have hs2 : ¬ group s < m := fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
        rcases mem_insert.mp ha with rfl | ha
        · simp [misses,ht,show j ≠ group s by omega]
        exact untouched hl s hs1 c _ ha)
      have hx' : X.card = 2^m := by
        unfold X
        rw [card_sdiff_of_subset hsub,live_count _ hi,live_count _ hi.le,pow_succ]
        have := Nat.two_pow_pos m
        omega
      rw [hx',card_univ,Fintype.card_bool] at hh
      exact (Nat.not_lt_of_le (hh.trans hb))
        (Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos m; omega : (2^m-1)*2 < 2^m*2) hpos)
  refine ⟨htag,hlate htag,?_⟩
  rw [← cost_exact hi.le hE (hlate htag)] at hb
  have hz' : (∑ a ∈ candidates (graph k) \ allPairs k m, price (insert e H) a) = 0 := by omega
  exact fun a ha hn => sum_eq_zero_iff.mp hz' a (mem_sdiff.mpr ⟨ha,hn⟩)
end GreedyShortcuts.Batch
