import LightEFTSpanners.CorrectedSeedTranslation

/-! Extend any feasible cut solution by bounded rational flow
coordinates. No algorithm for computing this extension is needed. -/
namespace LightEFTSpanners.SeedMatrix
open Finset Flow SimpleGraph SeedRounding StrictLP SeedBudget Raw
variable {n k H T : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
    {F E : Finset (Key n)} {w : Key n → ℕ} {e : Key n} {x : Key n → ℚ}
    {y : Commodities n}

def fill (x : Key n → ℚ) (y : Commodities n) (i : Col n) : ℚ :=
  match i with
  | none => 1
  | some (.inl e) => x e
  | some (.inr (a,b,u,v)) => y a b u v

theorem fraction_upper (hx : ∀ e, x e ≤ 1) (e : Key n) : fraction F x e ≤ 1 := by
  unfold fraction; split
  · exact le_rfl
  · exact hx _

theorem cap_upper (hx : ∀ e, x e ≤ 1) (u v : V n) :
    capQ G (fraction F x) u v ≤ 1 := by
  unfold capQ; split
  · exact fraction_upper hx _
  · exact zero_le_one

theorem compact_bound (h : Compact G k F x y) (i : Col n) : |fill x y i| ≤ 1 := by
  rcases i with _ | (e | ⟨a,b,u,v⟩)
  · exact (abs_one (α:=ℚ)).le
  · change |x e| ≤ 1
    rw [abs_of_nonneg (h.1 e).1]; exact (h.1 e).2
  · change |y a b u v| ≤ 1
    have hh := h.2 a b
    unfold PairConstraint at hh
    split at hh
    · split at hh
      · have hq (p q : V n) : y a b p q ≤ 1 :=
          (hh.cap p q).trans (cap_upper (fun f => (h.1 f).2) p q)
        exact abs_le.mpr ⟨by rw [hh.skew]; exact neg_le_neg (hq _ _),hq _ _⟩
      · simp [hh.2]
    · simp [hh]

theorem compact_meets (h : Compact G k F x y) (he : 1 ≤ 2*x e) (hc : cost E w H F x ≤ T) :
    Meets G k E w H F e T (fill x y) 0 := by
  have hclip : clip F x = fraction F x := by
    funext f
    exact min_eq_right (fraction_upper (fun j => (h.1 j).2) f)
  refine ⟨by rw [add_zero]; exact hc,by rw [add_zero]; exact he,
    fun f => by rw [neg_zero]; exact (h.1 f).1,?_⟩
  intro a b ha
  have hh := h.2 a b
  rw [PairConstraint,ite_eq_left ha] at hh
  change if connected G a b k then WeakShipment G (clip F x) a b k (y a b) 0
    else 1 ≤ fraction F x s(a,b) + 0
  split
  · rename_i ht
    rw [ite_eq_left ht] at hh
    rw [hclip]
    exact ⟨fun u v => by rw [hh.skew u v]; linarith,
      fun u v => by rw [add_zero]; exact hh.cap _ _,fun u => by rw [add_zero,hh.balance]⟩
  · rename_i ht
    rw [ite_eq_right ht] at hh
    rw [hh.1,add_zero]

theorem probe_complete_of_narrow
    (hw : Narrow (constraints G k E w H F e T) (T + 3*(H*paid w E) + 2*k + n + 5))
    (h : Possible E (cuts G) k w H F e T) : probe G k E w H F e T = true := by
  obtain ⟨x,hx,he,hc⟩ := h
  obtain ⟨y,hy⟩ := (compact_iff G k F x).mp hx
  have ht : fill x y none = 1 := rfl
  exact test_complete hw ht (compact_bound hy) ((matrix_iff ht).mpr (compact_meets hy he hc)) _ _

end LightEFTSpanners.SeedMatrix
