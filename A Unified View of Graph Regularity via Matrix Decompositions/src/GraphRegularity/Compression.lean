import GraphRegularity.Symmetric
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Positive
variable {V L : Type} [Fintype V] [Fintype L]

def bits (r K : ℕ) := Nat.clog 2 (K*r)
def terms (r K : ℕ) := 2*K*bits r K

theorem bits_bound (r K : ℕ) (hr : 0 < r) :
    K * unit (bits r K) * Real.sqrt r ≤ 1 := by
  have h : (K:ℝ) * r ≤ 2 ^ bits r K := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (K*r)
  rw [unit,mul_right_comm,← div_eq_mul_inv]
  apply (div_le_one (by positivity : (0:ℝ) < 2 ^ bits r K)).mpr
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

omit [Fintype V] in
theorem expansion_fin {I : Type} [Fintype I] {H : Mat V} (h : Expansion H I)
    {n : ℕ} (hn : Fintype.card I = n) : Expansion H (Fin n) := by
  obtain ⟨C,c,hp,he⟩ := h
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨fun i => C (e.symm i),fun i => c (e.symm i),fun i => hp _,fun p => ?_⟩
  rw [he]
  apply Fintype.sum_equiv e
  intro i
  simp

theorem compress (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (ht : 0 < total G.adj) (f : V → L) (H : Mat V)
    (hf : ∀ i j, f i = f j → ∀ k, H (i,k) = H (j,k))
    {B : ℝ} {r : ℕ} (hr : 0 < r)
    (he : ∀ C, |rect (G.adj-full d H) C| * Real.sqrt r ≤ B) :
    let K := Fintype.card L
    let Y := model G d hd ht f (bits r K)
    Expansion Y.edge (Fin (terms r K)) ∧
      ∀ C, |rect (G.adj-Y.adj) C| * Real.sqrt r ≤ 8*B + 2*total G.adj := by
  intro K Y
  have hp : 0 < Real.sqrt (r:ℝ) := by positivity
  obtain ⟨hx,hy⟩ := positive_transfer G d hd ht f H hf
    (fun C => (le_div_iff₀ hp).mpr (he C)) (bits r K)
  refine ⟨expansion_fin hx (by simp [terms,K,Fintype.card_prod,mul_assoc]),fun C => ?_⟩
  apply (mul_le_mul_of_nonneg_right (hy C) hp.le).trans
  rw [add_mul,mul_assoc 8,div_mul_cancel₀ _ hp.ne']
  apply add_le_add le_rfl
  have hh := mul_le_mul_of_nonneg_left (bits_bound r K hr) (show 0 ≤ 2 * total G.adj by positivity)
  unfold K at *
  linarith only [hh]

theorem positive10 (G : Graph V) {d : V → ℝ} {r : ℕ} {B : ℝ}
    (ht : 0 < total G.adj) (hr : 0 < r) (h : Pseudo G.adj d r B) :
    ∃ i < r, ∃ K ≤ min (Fintype.card V) (2^i), ∃ Y : Graph V,
      Y.node = adjusted G.adj d ∧ Expansion Y.edge (Fin (terms r K)) ∧
      ∀ C, |rect (G.adj-Y.adj) C| * Real.sqrt r ≤ 8*B + 2*total G.adj := by
  obtain ⟨i,hi,he⟩ := lemma10 _ hr h
  obtain ⟨C,c,hc⟩ := cuts G.adj h.1 i
  let g (v : V) (j : Fin i) := (C j).1 v
  let f : V → Set.range g := fun v => ⟨g v,v,rfl⟩
  have hf (v w) (hw : f v = f w) (k) :
      output G.adj d i (v,k) = output G.adj d i (w,k) := by
    rw [hc,hc]
    apply sum_congr rfl
    intro j _
    have hu : (C j).1 v = (C j).1 w := congrFun (congrArg Subtype.val hw : g v = g w) j
    simp [inside,hu]
  let K := Fintype.card (Set.range g)
  have hb : K ≤ 2^i := by
    have hh := Fintype.card_le_of_injective (Subtype.val : Set.range g → Fin i → Bool)
      Subtype.val_injective
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hh
    exact hh
  exact ⟨i,hi,K,le_min (Fintype.card_range_le g) hb,model G d h.1 ht f (bits r K),rfl,
    compress G d h.1 ht f _ hf hr he⟩

end GraphRegularity.Positive
