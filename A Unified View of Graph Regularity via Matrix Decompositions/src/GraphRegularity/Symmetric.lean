import GraphRegularity.Digits
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Positive
variable {V L I : Type} [Fintype V] [Fintype L] [Fintype I]

def Expansion (H : Mat V) (I : Type) [Fintype I] :=
  ∃ (C : I → Cut V) (c : I → ℝ), (∀ i, 0 ≤ c i) ∧
    ∀ p, H p = ∑ i, if inside (C i) p then c i else 0

def sym (H : Mat V) : Mat V := fun p => (H p + H p.swap) / 2

omit [Fintype V] in
theorem sym_expand (H : Mat V) (h : Expansion H I) : Expansion (sym H) (Bool × I) := by
  obtain ⟨C,c,hc,he⟩ := h
  refine ⟨fun i => if i.1 then C i.2 else (C i.2).swap,fun i => c i.2 / 2,
    fun i => div_nonneg (hc _) (by norm_num),fun p => ?_⟩
  rw [Fintype.sum_prod_type,Fintype.sum_bool,sym,he,he,add_div,sum_div,sum_div]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    simp [ite_div]
  · apply sum_congr rfl
    intro i _
    simp [inside,ite_div,and_comm]

theorem expand_direct (G : Graph V) (q : V → ℝ) (hq : ∀ i, 0 < q i) (f : V → L) (m : ℕ)
    :
    Expansion (direct G.adj q f m) (L × Fin m) := by
  refine ⟨cut G.adj q f,coeff q f,fun i => ?_,digits _ _ _ _⟩
  exact div_nonneg (unit_pos _).le (sum_nonneg fun j _ => (hq j).le)

theorem sym_error (G : Graph V) (d : V → ℝ) (H : Mat V) {E : ℝ}
    (he : ∀ C, |rect (G.adj - full d H) C| ≤ E) (C : Cut V) :
    |rect (G.adj - full d (sym H)) C| ≤ E := by
  let R := G.adj - full d H
  have ht : rect R C.swap = ∑ p : V × V, if inside C p then R p.swap else 0 := by
    apply Fintype.sum_equiv (Equiv.prodComm V V)
    intro p
    simp [inside,and_comm]
  have hh : rect (G.adj - full d (sym H)) C = (rect R C + rect R C.swap)/2 := by
    rw [ht,rect,rect,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro p _
    split
    · simp only [R,Pi.sub_apply,full,sym,G.adj_symm,Prod.fst_swap,Prod.snd_swap]
      ring
    · ring
  rw [hh,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_add_le _ _).trans ((add_le_add (he C) (he C.swap)).trans_eq (by ring)))

def adjusted (A : Mat V) (d : V → ℝ) (i : V) :=
  degree A i + total A / mass d * d i

theorem adjusted_info (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (ht : 0 < total G.adj) :
    let q := adjusted G.adj d
    (∀ i, 0 < q i) ∧ (∀ i, degree G.adj i ≤ q i) ∧ mass q = 2 * total G.adj := by
  have hv : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp [total] at ht
  have hm : 0 < mass d := sum_pos (fun i _ => hd i) univ_nonempty
  have hp (i) := mul_pos (div_pos ht hm) (hd i)
  refine ⟨fun i => add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => G.adj_nonneg (i,j)) (hp i),
    fun i => le_add_of_nonneg_right (hp i).le,?_⟩
  rw [mass]
  simp only [adjusted,sum_add_distrib,← mul_sum]
  change mass (degree G.adj) + _ / mass d * mass d = _
  rw [mass_degree,div_mul_cancel₀ _ hm.ne',two_mul]

def model (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i) (ht : 0 < total G.adj)
    (f : V → L) (m : ℕ) : Graph V where
  node := adjusted G.adj d
  positive := (adjusted_info G d hd ht).1
  edge := sym (direct G.adj (adjusted G.adj d) f m)
  nonneg p := by
    have h (x : V × V) : 0 ≤ direct G.adj (adjusted G.adj d) f m x :=
      div_nonneg (trunc_nn _ _) (weight_pos _ (adjusted_info G d hd ht).1 f x.1).le
    exact div_nonneg (add_nonneg (h p) (h p.swap)) (by norm_num)
  symm p := by simp [sym,add_comm]

theorem positive_transfer (G : Graph V) (d : V → ℝ) (hd : ∀ i, 0 < d i)
    (ht : 0 < total G.adj) (f : V → L) (H : Mat V)
    (hf : ∀ i j, f i = f j → ∀ k, H (i,k) = H (j,k))
    {E : ℝ} (he : ∀ C, |rect (G.adj-full d H) C| ≤ E) (m : ℕ) :
    let Y := model G d hd ht f m
    Expansion Y.edge (Bool × L × Fin m) ∧
      ∀ C, |rect (G.adj-Y.adj) C| ≤ 8*E + Fintype.card L * (2*total G.adj * unit m) := by
  let q := adjusted G.adj d
  obtain ⟨hq,hdom,hm⟩ := adjusted_info G d hd ht
  refine ⟨sym_expand _ (expand_direct G q hq f m),?_⟩
  apply sym_error
  intro C
  have ha := transfer G.adj G.adj_nonneg d hd q hq (total G.adj/mass d)
    (div_nonneg ht.le (mass_nn hd)) (fun _ => rfl) f H hf he C
  have hb := digit_error G q hq hdom f m C
  change mass q = _ at hm
  rw [hm] at hb
  rw [rect_sub] at ha hb ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

end GraphRegularity.Positive
