import LocalError.RealCharge
namespace LocalError.Network
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {N : Network V}
  {T : Finset (Sym2 V)} {ε : ℝ}

/-- L1112–1141 without normalization. Count the actual new edge
weight above a connected seed, including the zero-cost case. -/
theorem linearExtra (ht : N.Connected T) (hv : N.Valid T) (he : 0 < ε) :
    ∃ K, T ⊆ K ∧ N.Spans univ K ε ∧
      min 4 ε * (N.weight K - N.weight T) ≤ 540 * Fintype.card V * N.weight T := by
  have select (z : V × V) : ∃ p : N.G.Walk z.1 z.2, N.Short p ∧
      ∀ q : N.G.Walk z.1 z.2, N.Short q → N.peak p ≤ N.peak q := by
    obtain ⟨p,_⟩ := ht z.1 z.2
    exact best p
  choose p hs hp using select
  let f : Family N := ⟨p,hs,hp⟩
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let g := N.weight T / (Fintype.card V : ℝ)
  have hg : 0 ≤ g := div_nonneg (N.weight_nn T) hn.le
  have eq : (Fintype.card V : ℝ)*g = N.weight T := mul_div_cancel₀ _ hn.ne'
  obtain ⟨K,inc,sp,hk⟩ := f.account ht hv hg (radius_pos he).le (min_le_left _ _)
  have clip : min 4 ε = 4*radius ε := by
    unfold radius
    rcases le_total ε 4 with h|h
    · rw [min_eq_right h,min_eq_right (show ε/4 ≤ 1 by linarith)]; ring
    · rw [min_eq_left h,min_eq_left (show 1 ≤ ε/4 by linarith)]; ring
  refine ⟨K,inc,sp.relax (clip ▸ min_le_right _ _),?_⟩
  by_cases hz : N.weight T = 0
  · rw [Lamp.zero_case ht hz sp.1,hz]
    simp
  have hpos := lt_of_le_of_ne (N.weight_nn T) (Ne.symm hz)
  have hm : 0 ≤ ∑ x, N.mass T g x := sum_nonneg fun x _ => hg.trans (N.mass_ge T g x)
  have hub : (∑ x, N.mass T g x) ≤ 3*N.weight T := by linarith [N.mass_total T g]
  have hsq := (sq_le_sq₀ hm (by positivity : 0 ≤ 3*N.weight T)).mpr hub
  rw [clip]
  apply le_of_mul_le_mul_left _ (show 0 < g from div_pos hpos hn)
  calc
    _ ≤ 540*(N.weight T)^2 := by linarith only [hk,hsq]
    _ = 540*((Fintype.card V : ℝ)*g)*N.weight T := by rw [eq]; ring
    _ = _ := by ring

/-- Explicit total and incremental bounds when the seed has weight n/2.
The source takes ε/4 in (0,1] in Lemma 10. -/
theorem normalized21 (ht : N.Connected T) (hv : N.Valid T)
    (norm : N.weight T = Fintype.card V / (2:ℝ)) (he : 0 < ε) (small : ε ≤ 4) :
    ∃ K, T ⊆ K ∧ N.Spans univ K ε ∧
      ε * (N.weight K - N.weight T) ≤ 270 * (Fintype.card V : ℝ)^2 ∧
      ε * N.weight K ≤ 272 * (Fintype.card V : ℝ)^2 := by
  obtain ⟨K,inc,sp,h⟩ := linearExtra ht hv he
  rw [min_eq_right small,norm] at h
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  refine ⟨K,inc,sp,?_,?_⟩
  · rw [norm];linarith
  · nlinarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- A single output competes with every connected spanning subgraph.
The reciprocal dependence is linear for all positive real inputs. -/
theorem theorem21Linear (h : ∀ s t, Nonempty (N.G.Walk s t)) (he : 0 < ε) :
    ∃ K, N.Spans univ K ε ∧ ∀ T, N.Valid T → N.Connected T →
      N.weight K ≤ (1 + 540 * Fintype.card V / min 4 ε) * N.weight T := by
  obtain ⟨T,hv,ht,hmin⟩ := minimum h
  obtain ⟨K,_,sp,extra⟩ := linearExtra ht hv he
  have hp : 0 < min 4 ε := lt_min (by norm_num) he
  refine ⟨K,sp,fun U vu cu => le_trans ?_ (mul_le_mul_of_nonneg_left (hmin U vu cu)
    (show 0 ≤ 1 + 540 * Fintype.card V / min 4 ε by positivity))⟩
  rw [add_mul,one_mul,div_mul_eq_mul_div,add_comm,← sub_le_iff_le_add]
  apply (le_div_iff₀ hp).mpr
  rwa [mul_comm]
end LocalError.Network
