import LightEFTSpanners.CorrectedSeedMatrix

/-! Interpret every row. An upper bound of one on each directed
shipment cell implements clipping of fractional edge capacities. -/
namespace LightEFTSpanners.SeedMatrix
open Finset SimpleGraph Flow Raw SeedRounding SeedBudget StrictLP
variable {n k H T : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
    {F E : Finset (Key n)} {w : Key n → ℕ} {e : Key n} {z : Point n} {δ : ℚ}

theorem within_append (r s : List (Form n)) :
    Within (r++s) z δ ↔ Within r z δ ∧ Within s z δ := by
  simp only [Within,List.forall_mem_append]

theorem within_pairs (f : V n → V n → List (Form n)) :
    Within ((pairs n).flatMap fun p => f p.1 p.2) z δ ↔ ∀ a b, Within (f a b) z δ := by
  constructor
  · intro h a b r hr
    exact h r (List.mem_flatMap.mpr ⟨(a,b),pair_mem _,hr⟩)
  · intro h r hr
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hr
    exact h _ _ r hm

theorem cell_iff (ht : z none = 1) (a b u v : V n) :
    Within (cell G F a b u v) z δ ↔
      shipments z a b u v + shipments z a b v u ≤ δ ∧
      shipments z a b u v ≤ capQ G (clip F (fractions z)) u v + δ := by
  have he : capQ G (clip F (fractions z)) u v =
      min 1 (capQ G (fraction F (fractions z)) u v) := by
    unfold capQ; split <;> simp [clip]
  rw [he,← min_add_add_right,le_min_iff]
  simp only [Within,cell,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,eval_sub,eval_add,
    eval_capacity ht,eval_flow,eval_one ht,eval_zero]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨by linarith,by linarith,by linarith⟩

theorem balance_iff (ht : z none = 1) (a b : V n) :
    Within ((List.finRange n).map (balance k a b)) z δ ↔
      ∀ u, (k:ℚ)*((point a u:ℚ)-(point b u:ℚ)) ≤ (∑ v, shipments z a b u v) + δ := by
  simp only [Within,List.forall_mem_map,List.mem_finRange,true_implies,balance,eval_sub,
    eval_sum,eval_flow,eval_single,ht,mul_one,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  apply forall_congr'
  intro u
  constructor <;> intro h <;> linarith

theorem commodity_iff (ht : z none = 1) (a b : V n) :
    Within (commodity G k F a b) z δ ↔
    (G.Adj a b → if connected G a b k then
      WeakShipment G (clip F (fractions z)) a b k (shipments z a b) δ
      else 1 ≤ fraction F (fractions z) s(a,b) + δ) := by
  unfold commodity
  by_cases ha : G.Adj a b
  · simp only [ha,ite_true,true_implies]
    split
    · rw [within_append,within_pairs,balance_iff ht]
      simp only [cell_iff ht]
      exact ⟨fun h => ⟨fun u v => (h.1 u v).1,fun u v => (h.1 u v).2,h.2⟩,
        fun h => ⟨fun u v => ⟨h.skew u v,h.cap u v⟩,h.balance⟩⟩
    · simp only [Within,List.forall_mem_singleton,eval_sub,eval_avail ht,eval_one ht]
      constructor <;> intro h <;> linarith
  · simp [ha,Within]

def Meets (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) (F : Finset (Key n)) (e : Key n)
    (T : ℕ) (z : Point n) (δ : ℚ) : Prop :=
  cost E w H F (fractions z) ≤ (T:ℚ) + δ ∧ 1 ≤ 2*fractions z e + δ ∧
    (∀ f, -δ ≤ fractions z f) ∧ ∀ a b, G.Adj a b →
      if connected G a b k then
        WeakShipment G (clip F (fractions z)) a b k (shipments z a b) δ
      else 1 ≤ fraction F (fractions z) s(a,b) + δ

theorem matrix_iff (ht : z none = 1) :
    Within (constraints G k E w H F e T) z δ ↔ Meets G k E w H F e T z δ := by
  rw [constraints,within_append,within_append,within_pairs]
  simp only [commodity_iff ht]
  have he : Within ((allKeys n).map edge) z δ ↔ ∀ f, -δ ≤ fractions z f := by
    simp only [Within,List.forall_mem_map,key_mem,true_implies,eval_edge]
  rw [he]
  unfold Meets
  simp only [Within,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,eval_budget ht,eval_sub,
    eval_add,eval_edge,eval_one ht,and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl) <;> constructor <;> intro h <;> linarith

theorem probe_sound (h : probe G k E w H F e T = true) :
    Possible E (cuts G) k w H F e (T+1) := by
  obtain ⟨z,ht,hz⟩ := test_sound (precision_pos _ _ _) h
  obtain ⟨hc,he,hx,hp⟩ := (matrix_iff ht).mp hz
  refine price_repair ⟨hx,?_⟩ he hc rfl
  intro a b ha
  have hh := hp a b ha
  split
  · rename_i hn; rw [ite_eq_left hn] at hh; exact ⟨_,hh⟩
  · rename_i hn; rwa [ite_eq_right hn] at hh

end LightEFTSpanners.SeedMatrix
