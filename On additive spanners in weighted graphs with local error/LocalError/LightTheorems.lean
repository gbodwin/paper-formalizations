import LocalError.LightBound

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {ε : ℝ}
omit [DecidableEq V] in

/-- A minimum-weight connected spanning subgraph. Positive weights
make cycles unnecessary. The bounds compare with *every* connected
spanning subgraph so no assumption about a supplied tree is needed. -/
theorem minimum (h : ∀ s t, Nonempty (N.G.Walk s t)) :
    ∃ T, N.Valid T ∧ N.Connected T ∧
      ∀ H, N.Valid H → N.Connected H → N.weight T ≤ N.weight H := by
  classical
  let S : Finset (Finset (Sym2 V)) := univ.filter (fun T => N.Valid T ∧ N.Connected T)
  let E : Finset (Sym2 V) := univ.filter (fun e => e ∈ N.G.edgeSet)
  have hv : N.Valid E := fun _ he => (mem_filter.mp he).2
  have hc : N.Connected E := by
    intro s t
    obtain ⟨p⟩ := h s t
    exact ⟨p,fun _ he => mem_filter.mpr ⟨mem_univ _,p.edges_subset_edgeSet he⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_min_image S N.weight
    ⟨E,mem_filter.mpr ⟨mem_univ _,hv,hc⟩⟩
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hT
  exact ⟨T,h1,h2,fun H v c => hm H (mem_filter.mpr ⟨mem_univ _,v,c⟩)⟩

variable [Nonempty V]

/-- Theorem 2.1. A division-free inequality includes the singleton case. -/
theorem theorem21 (h : ∀ s t, Nonempty (N.G.Walk s t)) (he : 0 < ε) :
    ∃ K, N.Spans univ K ε ∧ ∀ T, N.Valid T → N.Connected T →
      N.weight K ≤ factor ε * Fintype.card V * N.weight T := by
  obtain ⟨T,hv,ht,hm⟩ := minimum h
  have seed (g : ℝ) (_ : 0 ≤ g) (_ : Fintype.card V*g = N.weight T) :
      ∃ I, N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+(Fintype.card V:ℝ))*N.weight T ∧
        N.Rich I (N.mass T g) (N.weight T) ((1:ℕ)*g) 0 := by
    refine ⟨T,hv,Subset.rfl,?_,by simpa using N.richZero T g⟩
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (N.weight_nn T))
  obtain ⟨K,hK,hc⟩ := lightBound ht hv he le_rfl zero_le_one
    1 (Fintype.card V) (by decide) Fintype.card_pos (by simp) seed
  refine ⟨K,by simpa using hK,?_⟩
  intro U v c
  exact hc.trans (mul_le_mul_of_nonneg_left (hm U v c)
    (mul_nonneg (factor_pos he).le (Nat.cast_nonneg _)))

/-- Theorem 2.2. Cubing keeps the n^(2/3) dependence exact. -/
theorem theorem22 (h : ∀ s t, Nonempty (N.G.Walk s t)) (he : 0 < ε) :
    ∃ K, N.Spans univ K (4+ε) ∧ ∀ T, N.Valid T → N.Connected T →
      N.weight K ^ 3 ≤ (4*factor ε)^3 * (Fintype.card V:ℝ)^2 * N.weight T ^ 3 := by
  obtain ⟨T,hv,ht,hm⟩ := minimum h
  obtain ⟨d,hd,hn,hu⟩ := rounding (Fintype.card V) 3 (by decide) Fintype.card_pos
  have seed (g : ℝ) (hg : 0 ≤ g) (eq : Fintype.card V*g = N.weight T) :
      ∃ I, N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+((d^2:ℕ):ℝ))*N.weight T ∧
        N.Rich I (N.mass T g) (N.weight T) (d*g) 1 := by
    obtain ⟨I,hi,inc,hc,hr⟩ := richOne ht hv hg d
    refine ⟨I,hi,inc,hc.trans ?_,hr⟩
    rw [← eq,Nat.cast_pow]
    exact le_of_eq (by ring)
  obtain ⟨K,hK,hc⟩ := lightBound ht hv he zero_le_one le_rfl
    d (d^2) hd (show 0 < d^2 by positivity) (by rw [show d*d^2=d^3 by ring]; exact hn) seed
  refine ⟨K,by simpa using hK,?_⟩
  intro U v c
  have hfac := factor_pos he
  have hweight := N.weight_nn U
  have hd' : (d:ℝ)^3 ≤ 2^3 * (Fintype.card V:ℝ) := by exact_mod_cast hu
  rw [Nat.cast_pow] at hc
  calc
    N.weight K^3 ≤ (factor ε * (d:ℝ)^2 * N.weight U)^3 := by
      exact pow_le_pow_left₀ (N.weight_nn K)
        (hc.trans (mul_le_mul_of_nonneg_left (hm U v c) (by positivity))) _
    _ = (factor ε * N.weight U)^3 * ((d:ℝ)^3)^2 := by ring
    _ ≤ (factor ε * N.weight U)^3 * (2^3*(Fintype.card V:ℝ))^2 := by gcongr
    _ = _ := by ring

end LocalError.Network
