import GreedyShortcuts.ChainCoverFlowResidual

/-! A second minimum-cost flow can recover residual prices using only a
primal optimizer. The artificial source sends one unit to each vertex.
The starting amounts represent its zero-cost outgoing arcs. -/
namespace GreedyShortcuts.FlowPriceTransport

open DirectedPaths CanonicalSegments SimpleGraph Finset ChainCoverFlow FiniteDifferenceConstraints
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {R : V → V → Prop} {cost : V → V → ℤ}

structure Flow (R : V → V → Prop) where
  amount : V → V → ℕ
  start : V → ℕ
  allowed : ∀ x y, 0 < amount x y → R x y
  amount_le : ∀ x y, amount x y ≤ Fintype.card V
  start_le : ∀ x, start x ≤ Fintype.card V
  balance : ∀ x, (∑ y, amount y x) + start x = (∑ y, amount x y) + 1

namespace Flow

omit [DecidableEq V] in
theorem total_supply (f : Flow R) : (∑ x, f.start x) = Fintype.card V := by
  have h : (∑ x, ((∑ y, f.amount y x) + f.start x)) =
      ∑ x, ((∑ y, f.amount x y) + 1) :=
    Finset.sum_congr rfl (fun x _ => f.balance x)
  have hc : (∑ _ : V, (1 : ℕ)) = Fintype.card V := by simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hc] at h
  rw [Finset.sum_comm (f := fun x y => f.amount y x)] at h
  exact Nat.add_left_cancel h

def IsMinCost (f : Flow R) (cost : V → V → ℤ) : Prop :=
  ∀ g : Flow R, (∑ x, ∑ y, (f.amount x y : ℤ)*cost x y) ≤
    (∑ x, ∑ y, (g.amount x y : ℤ)*cost x y)

private theorem walk_price_le {price : V → ℤ}
    (he : ∀ x y, R x y → price y ≤ price x + cost x y)
    {x y : V} (p : DWalk x y) (hp : Allowed R p) :
    price y ≤ price x + weight cost p := by
  induction p with
  | nil => simp [weight]
  | @cons x z y h p ih =>
    obtain ⟨he',hp'⟩ := (allowed_cons R h p).mp hp
    have ha := he x z he'
    have ht := ih hp'
    simp only [weight]
    omega

private theorem walk_tight {price : V → ℤ}
    (he : ∀ x y, R x y → price y ≤ price x + cost x y)
    {x y : V} (p : DWalk x y) (hp : Allowed R p)
    (hd : price y = price x + weight cost p) :
    Allowed (fun a b => R a b ∧ price b = price a + cost a b) p := by
  induction p with
  | nil => exact allowed_nil _ _
  | @cons x z y h p ih =>
    obtain ⟨he',hp'⟩ := (allowed_cons R h p).mp hp
    have ha := he x z he'
    have ht := walk_price_le he p hp'
    simp only [weight] at hd
    exact (allowed_cons _ h p).mpr ⟨⟨he',by omega⟩,ih hp' (by omega)⟩

private theorem exists_flow_on_tight_arcs (price : V → ℤ)
    (hn : ∀ v, price v ≤ 0)
    (he : ∀ x y, R x y → price y ≤ price x + cost x y)
    (ha : ∀ v, ∃ u, ∃ p : DWalk u v, Allowed R p ∧ p.IsPath ∧ weight cost p = price v) :
    ∃ f : Flow R, (∀ x, 0 < f.start x → price x = 0) ∧
      ∀ x y, 0 < f.amount x y → price y = price x + cost x y := by
  classical
  choose start p hp hsimple hw using ha
  have hstart (v : V) : price (start v) = 0 := by
    have hb := walk_price_le he (p v) (hp v)
    rw [hw] at hb
    have hn' := hn (start v)
    omega
  have ht (v : V) := walk_tight he (p v) (hp v) (by simp [hw,hstart])
  let amount (x y : V) := ∑ v,traverse (p v) x y
  let source (x : V) := ∑ v : V, if x = start v then 1 else 0
  have hlen (x y : V) : amount x y ≤ Fintype.card V := by
    calc
      _ ≤ ∑ _ : V, 1 := Finset.sum_le_sum (fun v _ => traverse_le_one (hsimple v) x y)
      _ = _ := by simp
  have hsource (x : V) : source x ≤ Fintype.card V := by
    calc
      _ ≤ ∑ _ : V, 1 := Finset.sum_le_sum (fun _ _ => by split <;> omega)
      _ = _ := by simp
  have hpositive {x y : V} (h : 0 < amount x y) :
      R x y ∧ price y = price x + cost x y := by
    by_contra hn'
    have hz (v : V) : traverse (p v) x y = 0 :=
      Nat.eq_zero_of_not_pos (fun hv => hn' (traverse_pos_edge (ht v) hv))
    simp [amount,hz] at h
  let f : Flow R := {
    amount := amount
    start := source
    allowed := fun _ _ h => (hpositive h).1
    amount_le := hlen
    start_le := hsource
    balance := by
      intro x
      have ha (v : V) := traverse_balance (p v) x
      have hs : (∑ v : V, if x = v then 1 else 0) = 1 := by simp
      change (∑ y, ∑ v, traverse (p v) y x) + source x =
        (∑ y, ∑ v, traverse (p v) x y) + 1
      rw [Finset.sum_comm (f := fun y v => traverse (p v) y x),
        Finset.sum_comm (f := fun y v => traverse (p v) x y),← hs]
      simp only [source,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => (ha v).symm)
  }
  refine ⟨f,?_,fun _ _ h => (hpositive h).2⟩
  intro x h
  by_contra heq
  have hh (v : V) : x ≠ start v := fun hv => heq (hv ▸ hstart v)
  simp [f,source,hh] at h

omit [DecidableEq V] in
private theorem cost_with_prices (f : Flow R) (price : V → ℤ) (cost : V → V → ℤ) :
    (∑ x, ∑ y, (f.amount x y : ℤ)*cost x y) =
      (∑ x, price x) + (∑ x, (f.start x : ℤ)*(-price x)) +
        ∑ x, ∑ y, (f.amount x y : ℤ)*(cost x y + price x - price y) := by
  have hb (x : V) : (∑ y, (f.amount y x : ℤ)) + f.start x =
      (∑ y, (f.amount x y : ℤ)) + 1 := by
    exact_mod_cast f.balance x
  have hswap : (∑ x, ∑ y, (f.amount x y : ℤ)*price y) =
      ∑ x, ∑ y, (f.amount y x : ℤ)*price x := Finset.sum_comm
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hswap]
  have he : (∑ x, price x) + (∑ x, (f.start x : ℤ)*(-price x)) =
      (∑ x, ∑ y, (f.amount y x : ℤ)*price x) -
      (∑ x, ∑ y, (f.amount x y : ℤ)*price x) := by
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_mul, mul_neg]
    have hs : (∑ y, (f.amount y x : ℤ)) - (∑ y, (f.amount x y : ℤ)) =
        1 - (f.start x : ℤ) := by linarith only [hb x]
    rw [hs]
    ring
  rw [he]
  ring

/-- Every integral optimum uses only tight residual arcs and starts at
zero-price vertices. Thus any path in its support gives the same price. -/
theorem optimal_support_tight (f : Flow R) (hf : f.IsMinCost cost)
    (price : V → ℤ) (hn : ∀ v, price v ≤ 0)
    (he : ∀ x y, R x y → price y ≤ price x + cost x y)
    (ha : ∀ v, ∃ u, ∃ p : DWalk u v, Allowed R p ∧ p.IsPath ∧ weight cost p = price v) :
    (∀ x, 0 < f.start x → price x = 0) ∧
      ∀ x y, 0 < f.amount x y → price y = price x + cost x y := by
  obtain ⟨g,hgs,hga⟩ := exists_flow_on_tight_arcs price hn he ha
  have hgs' (x : V) : (g.start x : ℤ)*(-price x) = 0 := by
    by_cases h : 0 < g.start x
    · simp [hgs x h]
    · simp [Nat.eq_zero_of_not_pos h]
  have hga' (x y : V) : (g.amount x y : ℤ)*(cost x y + price x - price y) = 0 := by
    by_cases h : 0 < g.amount x y
    · rw [hga x y h]
      have hzero : cost x y + price x - (price x + cost x y) = 0 := by ring
      simp [hzero]
    · simp [Nat.eq_zero_of_not_pos h]
  have hsn (x : V) : 0 ≤ (f.start x : ℤ)*(-price x) :=
    mul_nonneg (by positivity) (neg_nonneg.mpr (hn x))
  have han (x y : V) : 0 ≤ (f.amount x y : ℤ)*(cost x y + price x - price y) := by
    by_cases h : 0 < f.amount x y
    · exact mul_nonneg (by positivity) (by have := he x y (f.allowed x y h); omega)
    · simp [Nat.eq_zero_of_not_pos h]
  have ho := hf g
  rw [f.cost_with_prices price cost,g.cost_with_prices price cost] at ho
  simp only [hgs',hga',Finset.sum_const_zero,add_zero] at ho
  have hs := Finset.sum_nonneg (s := univ) (fun x _ => hsn x)
  have hp := Finset.sum_nonneg (s := univ) (fun x _ =>
    Finset.sum_nonneg (s := univ) (fun y _ => han x y))
  constructor
  · intro x h
    have hl := Finset.single_le_sum (fun v _ => hsn v) (Finset.mem_univ x)
    have hz : (f.start x : ℤ)*(-price x) = 0 := by linarith only [hs,hp,ho,hl,hsn x]
    exact neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.ne_of_gt h))
  · intro x y h
    have hl := Finset.single_le_sum (fun v _ => han x v) (Finset.mem_univ y)
    have hr := Finset.single_le_sum
      (fun v _ => Finset.sum_nonneg (s := univ) (fun w _ => han v w)) (Finset.mem_univ x)
    have hz : (f.amount x y : ℤ)*(cost x y + price x - price y) = 0 := by
      linarith only [hs,hp,ho,hl,hr,han x y]
    have hh := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.ne_of_gt h)
    omega

/-- Every vertex can be reached in the positive-flow support from a
positive starting arc, even when the optimizer includes zero-cost cycles. -/
theorem support_reaches (f : Flow R) (v : V) :
    ∃ x, 0 < f.start x ∧ Reachable (fun a b => 0 < f.amount a b) x v := by
  classical
  let live (y : V) := ∃ x, 0 < f.start x ∧ Reachable (fun a b => 0 < f.amount a b) x y
  let left := univ.filter (fun y => ¬ live y)
  have hl (y : V) : y ∈ left ↔ ¬ live y := by simp [left]
  have hstart {y : V} (hy : y ∈ left) : f.start y = 0 :=
    Nat.eq_zero_of_not_pos (fun h => (hl y).mp hy ⟨y,h,reachable_refl _ _⟩)
  have hnone {x y : V} (hx : x ∉ left) (hy : y ∈ left) : f.amount x y = 0 := by
    obtain ⟨a,ha,hreach⟩ : live x := by simpa only [hl,not_not] using hx
    exact Nat.eq_zero_of_not_pos (fun h =>
      (hl y).mp hy ⟨a,ha,reachable_trans hreach (reachable_edge h)⟩)
  by_contra hbad
  have hv : v ∈ left := (hl v).mpr hbad
  have hcard : 0 < left.card := Finset.card_pos.mpr ⟨v,hv⟩
  have hsum : (∑ y ∈ left, ∑ x, f.amount x y) =
      (∑ y ∈ left, ∑ x, f.amount y x) + left.card := by
    have hb (y : V) (hy : y ∈ left) := f.balance y
    have hb' (y : V) (hy : y ∈ left) :
        (∑ x, f.amount x y) = (∑ x, f.amount y x) + 1 := by
      simpa only [hstart hy,add_zero] using hb y hy
    rw [Finset.sum_congr rfl hb',Finset.sum_add_distrib]
    simp
  have hle : (∑ y ∈ left, ∑ x, f.amount x y) ≤ (∑ y ∈ left, ∑ x, f.amount y x) := by
    calc
      _ = ∑ y ∈ left, ∑ x ∈ left, f.amount x y := by
        apply Finset.sum_congr rfl
        intro y hy
        exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hnone hx hy)).symm
      _ = ∑ y ∈ left, ∑ x ∈ left, f.amount y x := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  omega

end Flow

/-- The cited exact min-cost flow solver can supply the residual prices
with one more primal solve. Any optimum of the auxiliary instance gives
a spanning support of tight paths from its artificial source. -/
theorem split_optimum_price_support {G : V → V → Prop} {cap value : ℕ}
    (f : ChainCoverFlow.Flow G cap value) (hG : Acyclic G) (hf : f.IsMinCost)
    (g : Flow f.residual) (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice G)) :
    ∃ price : Vertex V → ℤ, f.PriceCertificate price ∧
      (∀ v, -(Fintype.card (Vertex V) : ℤ) ≤ price v ∧ price v ≤ 0) ∧
      (∀ x, 0 < g.start x → price x = 0) ∧
      (∀ x y, 0 < g.amount x y → price y = price x + ChainCoverFlow.Flow.residualPrice G x y) ∧
      ∀ v, ∃ x, 0 < g.start x ∧ Reachable (fun a b => 0 < g.amount a b) x v := by
  obtain ⟨price,hbound,he,ha⟩ := f.exists_attained_residual_prices hG hf
  obtain ⟨hstart,hedge⟩ := g.optimal_support_tight hg price (fun v => (hbound v).2) he ha
  exact ⟨price,f.priceCertificate_of_residual_constraints hG price he,hbound,hstart,hedge,g.support_reaches⟩

end GreedyShortcuts.FlowPriceTransport
