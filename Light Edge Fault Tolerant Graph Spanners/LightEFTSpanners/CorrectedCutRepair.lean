import LightEFTSpanners.CorrectedApproximateShipment

/-! Increase every residual fraction by a small amount, capped at
one. On a cut with an unsaturated edge the increase on that edge
alone pays for all of the cut's possible shipment error. -/
namespace LightEFTSpanners.Flow
open Finset SimpleGraph ConnectivityCuts SeedRounding
variable {n k : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
  {F : Finset (Sym2 (V n))} {x : Sym2 (V n) → ℚ} {δ : ℚ}

def clip (F : Finset (Sym2 (V n))) (x : Sym2 (V n) → ℚ) (e : Sym2 (V n)) :=
  min 1 (fraction F x e)

def repair (x : Sym2 (V n) → ℚ) (δ : ℚ) (e : Sym2 (V n)) :=
  min 1 (x e + allowance n * δ)

def Almost (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (F : Finset (Sym2 (V n))) (x : Sym2 (V n) → ℚ) (δ : ℚ) :=
  (∀ e, -δ ≤ x e) ∧
  ∀ a b, G.Adj a b →
    if connected G a b k then ∃ y, WeakShipment G (clip F x) a b k y δ
    else 1 ≤ fraction F x s(a,b) + δ

theorem allowance_le (hd : 0 ≤ δ) (n : ℕ) : δ ≤ allowance n * δ := by
  apply le_mul_of_one_le_left hd
  exact_mod_cast (show 1 ≤ allowance n by unfold allowance; omega)

theorem repair_cut (hd : 0 ≤ δ) (S : Finset (Sym2 (V n))) (hk : k ≤ S.card)
    (h : (k:ℚ) ≤ (∑ e ∈ S, clip F x e) + allowance n * δ) :
    (k:ℚ) ≤ ∑ e ∈ S, fraction F (repair x δ) e := by
  have hp : 0 ≤ (allowance n:ℚ)*δ := hd.trans (allowance_le hd n)
  by_cases ha : ∀ e ∈ S, fraction F (repair x δ) e = 1
  · rw [sum_congr rfl ha,sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hk
  push Not at ha
  obtain ⟨e,he,hn⟩ := ha
  have hF : e ∉ F := by intro hm; simp [fraction,hm] at hn
  rw [fraction,ite_eq_right hF,repair] at hn
  have hlt : x e + allowance n * δ < 1 :=
    lt_of_not_ge (fun ha => hn (min_eq_left ha))
  have hi (f) : clip F x f ≤ fraction F (repair x δ) f := by
    by_cases hf : f ∈ F
    · simp [clip,fraction,hf]
    · simp only [clip,fraction,hf,ite_false,repair]
      exact min_le_min le_rfl (le_add_of_nonneg_right hp)
  apply h.trans
  rw [← add_sum_erase _ _ he,← add_sum_erase S (fraction F (repair x δ)) he,add_right_comm]
  apply add_le_add _ (sum_le_sum fun f _ => hi f)
  simp only [clip,fraction,hF,ite_false,repair,min_eq_right hlt.le]
  exact add_le_add_left (min_le_right _ _) _

theorem repair_feasible (hd : 0 ≤ δ) (h : Almost G k F x δ) :
    SeedRounding.Feasible (cuts G) k F (repair x δ) := by
  rw [feasible_demand]
  have ha := allowance_le hd n
  refine ⟨fun e => ⟨le_min zero_le_one (by linarith [h.1 e]),min_le_left _ _⟩,?_⟩
  intro a b hab
  have hh := h.2 a b hab
  split
  · rename_i hc
    rw [ite_eq_left hc] at hh
    obtain ⟨y,hy⟩ := hh
    intro S hs ht
    classical
    have hk := edgeReachable_le_cut G S ((connected_iff G a b k).mp hc) hs ht
    apply repair_cut hd _ hk
    simpa only [Set.coe_toFinset] using weak_cut hd hy S.toFinset
      (by simpa using hs) (by simpa using ht)
  · rename_i hc
    rw [ite_eq_right hc] at hh
    unfold fraction at *
    split
    · rfl
    · rename_i hn
      rw [ite_eq_right hn] at hh
      exact min_eq_left (by linarith)

end LightEFTSpanners.Flow
