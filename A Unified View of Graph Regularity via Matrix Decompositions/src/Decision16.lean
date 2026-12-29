import Clauses16
noncomputable section
open Finset
namespace GraphRegularity.ClauseReduction
open Clique
variable {m n : ℕ} (F : Formula m n)

-- The signed quotient of Theorem 19 with all dᵢ = 1.
def objective (S T : Finset (Occ m)) : ℝ :=
  (∑ p ∈ S ×ˢ T, (data F p : ℝ)) / Real.sqrt ((S.card:ℝ)*T.card)

def threshold (m : ℕ) : ℤ := (D m : ℤ) + m - 1

theorem threshold_eq (m : ℕ) : (threshold m : ℝ) = boost (Occ m) + m - 1 := by
  simp [threshold,D,P,boost,cost,penalty,Occ,Fintype.card_prod]

theorem objective_eq (S T : Finset (Occ m)) :
    objective F S T = sub (hard (compatible F)) S T / Real.sqrt ((S.card:ℝ)*T.card) := by
  simp only [objective,sub,data_eq]

theorem on_clique (S : Finset (Occ m)) (hp : S.Nonempty) (hs : complete (compatible F) S) :
    objective F S S = boost (Occ m) + S.card - 1 := by
  have ha : 0 ≤ sub (hard (compatible F)) S S := by
    apply sum_nonneg
    intro p h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    by_cases he : p.1 = p.2
    · simp [hard,off,he,boost_pos.le]
    simp [hard,off,he,hs _ hi _ hj he]
  rw [objective_eq,← at_clique (compatible F) S hp hs,Clique.val,abs_of_nonneg ha]

theorem same {V : Type} [Fintype V] (e : Rel V) (S : Finset V) :
    sub (hard e) S S = (S.card:ℝ)*boost V + sub (off e) S S := by
  classical
  rw [calc_sub,inter_self]

theorem recover (hm : 0 < m) (S T : Finset (Occ m)) (hs : S.Nonempty)
    (h : (threshold m : ℝ) ≤ objective F S T) :
    S = T ∧ ∀ j : Fin m, ∃ r : Fin 3, decode F S (F (j,r)).1 = (F (j,r)).2 := by
  rw [threshold_eq] at h
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hb : boost (Occ m) ≤ objective F S T := by linarith
  have hl : objective F S T ≤ Clique.val (hard (compatible F)) S T := by
    rw [objective_eq,Clique.val]
    exact div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
  have he := equal_sides (compatible F) S T (hb.trans hl)
  subst T
  have hc : complete (compatible F) S := by
    by_contra hn
    have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    rw [objective_eq,same,Real.sqrt_mul_self hp.le,le_div_iff₀ hp] at hb
    linarith only [hb,broken (compatible F) S hn]
  rw [on_clique F S hs hc] at h
  have hcard : (m:ℝ) ≤ S.card := by linarith
  exact ⟨rfl,set_to_sat F S hc (by exact_mod_cast hcard)⟩

theorem reduction19 (hm : 0 < m) :
    Sat F ↔ ∃ S T : Finset (Occ m), S.Nonempty ∧ T.Nonempty ∧
      (threshold m : ℝ) ≤ objective F S T := by
  constructor
  · intro h
    obtain ⟨S,hs,he⟩ := sat_to_set F h
    have hp := card_pos.mp (he.symm ▸ hm : 0 < S.card)
    exact ⟨S,S,hp,hp,by rw [threshold_eq,on_clique F S hp hs,he]⟩
  rintro ⟨S,T,hs,_,h⟩
  exact ⟨decode F S,(recover F hm S T hs h).2⟩

-- Integer-only decision test. A negative numerator cannot pass by squaring.
def check (S T : Finset (Occ m)) : Bool :=
  let a := ∑ p ∈ S ×ˢ T, data F p
  decide (0 ≤ a ∧ threshold m ^ 2 * ((S.card:ℤ)*T.card) ≤ a^2)

theorem test_iff (hm : 0 < m) (S T : Finset (Occ m)) (hs : S.Nonempty) (ht : T.Nonempty) :
    check F S T = true ↔ (threshold m : ℝ) ≤ objective F S T := by
  have hc : 0 < (S.card:ℝ) * T.card := mul_pos (by exact_mod_cast card_pos.mpr hs)
    (by exact_mod_cast card_pos.mpr ht)
  have hp : 0 ≤ (threshold m:ℝ) := by
    rw [threshold_eq]
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith [boost_pos (V := Occ m)]
  simp only [check,decide_eq_true_eq,objective,le_div_iff₀ (Real.sqrt_pos.mpr hc)]
  have he : ∀ (a : ℝ), (0 ≤ a ∧ (threshold m:ℝ)^2 * ((S.card:ℝ)*T.card) ≤ a^2) ↔
      (threshold m:ℝ) * Real.sqrt ((S.card:ℝ)*T.card) ≤ a := by
    intro a
    have hn := mul_nonneg hp (Real.sqrt_nonneg ((S.card:ℝ)*T.card))
    simpa only [mul_pow,Real.sq_sqrt hc.le] using (show 0 ≤ a ∧
      ((threshold m:ℝ)*Real.sqrt ((S.card:ℝ)*T.card))^2 ≤ a^2 ↔
      (threshold m:ℝ)*Real.sqrt ((S.card:ℝ)*T.card) ≤ a from
      ⟨fun h => le_of_sq_le_sq h.2 h.1,fun h => ⟨hn.trans h,pow_le_pow_left₀ hn h _⟩⟩)
  rw [← he]
  norm_cast

theorem optimizer_decides (hm : 0 < m) (S T : Finset (Occ m)) (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ U W : Finset (Occ m), U.Nonempty → W.Nonempty → objective F U W ≤ objective F S T) :
    check F S T = true ↔ Sat F := by
  rw [test_iff F hm S T hs ht,reduction19 F hm]
  exact ⟨fun g => ⟨S,T,hs,ht,g⟩,fun ⟨U,W,hu,hw,g⟩ => g.trans (h U W hu hw)⟩

end GraphRegularity.ClauseReduction
