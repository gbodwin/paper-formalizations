import GreedyShortcuts.ChainCoverFlowDual

/-! Difference constraints on a finite relation with bounded integral costs.
This argument is independent of how absence of negative cycles is proved. -/
namespace GreedyShortcuts.FiniteDifferenceConstraints

open DirectedPaths SimpleGraph ShortcutWalk Finset
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
def weight (c : V → V → ℤ) {s t : V} : DWalk s t → ℤ
  | .nil => 0
  | @Walk.cons _ _ s u _ _ p => c s u + weight c p

omit [Fintype V] [DecidableEq V] in
theorem weight_append (c : V → V → ℤ) {s u t : V} (p : DWalk s u) (q : DWalk u t) :
    weight c (p.append q) = weight c p + weight c q := by
  induction p with
  | nil => simp [weight]
  | cons a p ih => simp [weight,ih,add_assoc]

variable (R : V → V → Prop) (c : V → V → ℤ)

def NonnegativeCycles : Prop :=
  ∀ {x y : V} (h : (⊤ : SimpleGraph V).Adj x y) (p : DWalk y x),
    p.IsPath → Allowed R (.cons h p) → 0 ≤ weight c (.cons h p)

theorem no_heavier_path (h : NonnegativeCycles R c) {s t : V} (p : DWalk s t) (hp : Allowed R p) :
    ∃ q : DWalk s t, Allowed R q ∧ q.IsPath ∧ weight c q ≤ weight c p := by
  induction p with
  | nil => exact ⟨.nil,hp,by simp,rfl.le⟩
  | @cons s u t hs p ih =>
    obtain ⟨ha,hp'⟩ := (allowed_cons _ hs p).mp hp
    obtain ⟨q,hq,hpath,hwt⟩ := ih hp'
    by_cases hmem : s ∈ q.support
    · let pre := q.takeUntil s hmem
      let post := q.dropUntil s hmem
      have hsplit : pre.append post = q := q.take_spec hmem
      have has : Allowed R (pre.append post) := hsplit.symm ▸ hq
      have hh := (allowed_append R pre post).mp has
      have hcyc := h hs pre (hpath.takeUntil hmem) ((allowed_cons _ hs pre).mpr ⟨ha,hh.1⟩)
      have hpos : 0 ≤ c s u + weight c pre := hcyc
      refine ⟨post,hh.2,hpath.dropUntil hmem,?_⟩
      have hw := weight_append c pre post
      rw [hsplit] at hw
      change weight c post ≤ c s u + weight c p
      omega
    · exact ⟨.cons hs q,(allowed_cons _ hs q).mpr ⟨ha,hq⟩,
        (Walk.cons_isPath_iff _ _).mpr ⟨hpath,hmem⟩,Int.add_le_add_left hwt _⟩

theorem lower_bound {b : ℕ} (hb : ∀ x y, R x y → -(b : ℤ) ≤ c x y)
    {s t : V} (p : DWalk s t) (hp : Allowed R p) : -(b : ℤ)*p.length ≤ weight c p := by
  induction p with
  | nil => simp [weight]
  | @cons s u _ a p ih =>
    obtain ⟨he,hp⟩ := (allowed_cons _ a p).mp hp
    simpa only [weight,Walk.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm] using
      add_le_add (hb s u he) (ih hp)

/-- The residual prices are bounded and attained by simple walks with
arbitrary starts. -/
theorem exists_bounded_attained_price (h : NonnegativeCycles R c) (b : ℕ)
    (hb : ∀ x y, R x y → -(b : ℤ) ≤ c x y) (hloop : ∀ x, R x x → 0 ≤ c x x) :
    ∃ price : V → ℤ, (∀ x, -(b : ℤ)*Fintype.card V ≤ price x ∧ price x ≤ 0) ∧
      (∀ x y, R x y → price y ≤ price x+c x y) ∧
      ∀ v, ∃ u, ∃ p : DWalk u v, Allowed R p ∧ p.IsPath ∧ weight c p = price v := by
  classical
  let W (v : V) := (Icc (-(b : ℤ)*Fintype.card V) 0).filter
    (fun a => ∃ u, ∃ p : DWalk u v, Allowed R p ∧ weight c p = a)
  have hW (v : V) : (W v).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,le_rfl⟩,v,.nil,allowed_nil R v,rfl⟩⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  let price (v : V) := (W v).min' (hW v)
  have hprice (v : V) := mem_filter.mp (Finset.min'_mem (W v) (hW v))
  have price_le {u v : V} (p : DWalk u v) (hp : Allowed R p) : price v ≤ weight c p := by
    obtain ⟨q,hq,hpath,hqw⟩ := no_heavier_path R c h p hp
    by_cases hn : weight c q ≤ 0
    · have hl : -(b : ℤ)*Fintype.card V ≤ weight c q := by
        apply le_trans _ (lower_bound R c hb q hq)
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast hpath.length_lt.le) (by omega)
      exact (Finset.min'_le (W v) _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hn⟩,u,q,hq,rfl⟩)).trans hqw
    · exact (mem_Icc.mp (hprice v).1).2.trans (le_of_lt (not_le.mp hn)) |>.trans hqw
  refine ⟨price,fun v => mem_Icc.mp (hprice v).1,?_,?_⟩
  swap
  · intro v
    obtain ⟨u,p,hp,hw⟩ := (hprice v).2
    obtain ⟨q,hq,hpath,hqw⟩ := no_heavier_path R c h p hp
    exact ⟨u,q,hq,hpath,(hqw.trans_eq hw).antisymm (price_le q hq)⟩
  intro x y hxy
  obtain ⟨u,p,hp,hw⟩ := (hprice x).2
  by_cases he : x=y
  · subst y
    exact le_add_of_nonneg_right (hloop x hxy)
  · have ha : (⊤ : SimpleGraph V).Adj x y := by simpa using he
    let q : DWalk x y := .cons ha .nil
    have hq : Allowed R q := (allowed_cons _ _ _).mpr ⟨hxy,allowed_nil R y⟩
    have hpq := price_le (p.append q) ((allowed_append _ _ _).mpr ⟨hp,hq⟩)
    simpa only [weight_append,q,weight,add_zero,hw] using hpq

/-- Prices can be chosen between minus the vertex count times the maximum
negative edge size and zero. The result allows arbitrary starts. -/
theorem exists_bounded_price (h : NonnegativeCycles R c) (b : ℕ)
    (hb : ∀ x y, R x y → -(b : ℤ) ≤ c x y) (hloop : ∀ x, R x x → 0 ≤ c x x) :
    ∃ price : V → ℤ, (∀ x, -(b : ℤ)*Fintype.card V ≤ price x ∧ price x ≤ 0) ∧
      ∀ x y, R x y → price y ≤ price x+c x y := by
  obtain ⟨price,hbound,hedge,_⟩ := exists_bounded_attained_price R c h b hb hloop
  exact ⟨price,hbound,hedge⟩

end GreedyShortcuts.FiniteDifferenceConstraints

namespace GreedyShortcuts.ChainCoverFlow.Flow

open DirectedPaths CanonicalSegments SimpleGraph Finset
open LinearDistancePreservers.ConsistentTiebreaking
open GreedyShortcuts.FiniteDifferenceConstraints

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
variable {cap value : ℕ} (f : Flow G cap value)

private theorem edge_of_room {x y : Vertex V} (h : f.amount x y < capacity G cap x y) : edge G x y := by
  classical
  by_contra hn
  simp [capacity,hn] at h

private theorem edge_not_reverse (hG : Acyclic G) {x y : Vertex V} (h : edge G x y) : ¬ edge G y x :=
  fun hr => (asymm (rank_lt_of_edge hG h)) (rank_lt_of_edge hG hr)

def residual (x y : Vertex V) : Prop :=
  f.amount x y < capacity G cap x y ∨ f.supportEdge y x

theorem residual_irreflexive (hG : Acyclic G) (x : Vertex V) : ¬ f.residual x x := by
  intro h
  have he : edge G x x := h.elim f.edge_of_room f.edge_of_positive
  exact (lt_irrefl _) (rank_lt_of_edge hG he)

private noncomputable def arcPrice (G : V → V → Prop) (x y : Vertex V) : ℤ := by
  classical
  exact if edge G x y then cost x y else 0

noncomputable def residualPrice (G : V → V → Prop) (x y : Vertex V) : ℤ :=
  arcPrice G x y - arcPrice G y x

theorem residualPrice_forward (hG : Acyclic G) {x y : Vertex V} (h : edge G x y) :
    residualPrice G x y = cost x y := by
  classical
  simp [residualPrice,arcPrice,h,edge_not_reverse hG h]

theorem residualPrice_backward (hG : Acyclic G) {x y : Vertex V} (h : edge G x y) :
    residualPrice G y x = -cost x y := by
  classical
  simp [residualPrice,arcPrice,h,edge_not_reverse hG h]

private theorem weight_eq_traversal (c : Vertex V → Vertex V → ℤ) {s t : Vertex V}
    (p : DWalk s t) : weight c p = ∑ x, ∑ y, (traverse p x y : ℤ)*c x y := by
  induction p with
  | nil => simp [weight,traverse]
  | @cons s u t a p ih =>
    have hs : (∑ x, ∑ y, (if x=s ∧ y=u then c x y else 0)) = c s u := by
      have h (x : Vertex V) : (∑ y, (if x=s ∧ y=u then c x y else 0)) =
          if x=s then c s u else 0 := by
        by_cases he : x=s <;> simp [he]
      simp [h]
    simp only [weight,traverse,Nat.cast_add,add_mul,sum_add_distrib,ih,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,ite_mul,one_mul,zero_mul,hs]

private noncomputable def delta {z : Vertex V} (q : DWalk z z) (x y : Vertex V) : ℤ := by
  classical
  exact if edge G x y then (traverse q x y : ℤ) - (traverse q y x : ℤ) else 0

private theorem delta_difference (hG : Acyclic G) {z : Vertex V}
    {q : DWalk z z} (hq : Allowed f.residual q) (x y : Vertex V) :
    delta (G:=G) q x y - delta (G:=G) q y x = (traverse q x y : ℤ) - (traverse q y x : ℤ) := by
  classical
  by_cases hx : edge G x y
  · simp [delta,hx,edge_not_reverse hG hx]
  by_cases hy : edge G y x
  · simp [delta,hx,hy]
  have hzero (a b : Vertex V) (ha : ¬ edge G a b) (hb : ¬ edge G b a) : traverse q a b = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hh
    rcases traverse_pos_edge hq hh with hr | hp
    · exact ha (f.edge_of_room hr)
    · exact hb (f.edge_of_positive hp)
  simp [delta,hx,hy,hzero x y hx hy,hzero y x hy hx]

private theorem delta_balanced (hG : Acyclic G) {z : Vertex V} {q : DWalk z z}
    (hq : Allowed f.residual q) (x : Vertex V) :
    (∑ y, delta (G:=G) q x y) = ∑ y, delta (G:=G) q y x := by
  have ht := traverse_balance q x
  have he : (∑ y, traverse q x y) = ∑ y, traverse q y x := Nat.add_right_cancel ht
  have he' : (∑ y, (traverse q x y : ℤ)) = ∑ y, (traverse q y x : ℤ) := by exact_mod_cast he
  have hd : (∑ y, delta (G:=G) q x y) - (∑ y, delta (G:=G) q y x) =
      (∑ y, (traverse q x y : ℤ)) - (∑ y, (traverse q y x : ℤ)) := by
    simp only [← Finset.sum_sub_distrib,delta_difference f hG hq]
  omega

private theorem delta_cost {z : Vertex V} (q : DWalk z z) :
    ∑ x, ∑ y, delta (G:=G) q x y * cost x y = weight (residualPrice G) q := by
  classical
  have hterm (x y : Vertex V) : delta (G:=G) q x y * cost x y =
      (traverse q x y : ℤ)*arcPrice G x y-(traverse q y x : ℤ)*arcPrice G x y := by
    by_cases he : edge G x y <;> simp [delta,arcPrice,he,sub_mul]
  rw [weight_eq_traversal]
  simp only [hterm,residualPrice,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

private theorem update_bounds (hG : Acyclic G) {z : Vertex V} {q : DWalk z z}
    (hq : Allowed f.residual q) (hcount : ∀ x y, traverse q x y ≤ 1) (x y : Vertex V) :
    0 ≤ (f.amount x y : ℤ) + delta (G:=G) q x y ∧
      (f.amount x y : ℤ) + delta (G:=G) q x y ≤ (capacity G cap x y : ℤ) := by
  classical
  by_cases he : edge G x y
  · have hin : 0 < traverse q x y → f.amount x y < capacity G cap x y := by
      intro ht
      exact (traverse_pos_edge hq ht).resolve_right
        (fun hp => edge_not_reverse hG he (f.edge_of_positive hp))
    have hout : 0 < traverse q y x → 0 < f.amount x y := by
      intro ht
      exact (traverse_pos_edge hq ht).resolve_left
        (fun hp => edge_not_reverse hG he (f.edge_of_room hp))
    simp only [delta,ite_eq_left he]
    have hb := f.bounded x y
    have hxy := hcount x y
    have hyx := hcount y x
    by_cases hx : 0 < traverse q x y <;> by_cases hy : 0 < traverse q y x
    · have := hin hx
      have := hout hy
      omega
    · have := hin hx
      omega
    · have := hout hy
      omega
    · omega
  · simp only [delta,ite_eq_right he,add_zero]
    exact ⟨by omega,by exact_mod_cast f.bounded x y⟩

/-- Add one unit along the residual cycle. A backward dart removes one
unit from its original row. The balance is unchanged. -/
noncomputable def cancelCycle (hG : Acyclic G) {z : Vertex V} (q : DWalk z z)
    (hq : Allowed f.residual q) (hcount : ∀ x y, traverse q x y ≤ 1) : Flow G cap value := by
  have hb (x y : Vertex V) := f.update_bounds hG hq hcount x y
  let amounts (x y : Vertex V) := ((f.amount x y : ℤ)+delta (G:=G) q x y).toNat
  have ham (x y : Vertex V) : (amounts x y : ℤ) = (f.amount x y : ℤ)+delta (G:=G) q x y :=
    Int.toNat_of_nonneg (hb x y).1
  exact {
    amount := amounts
    bounded x y := by exact_mod_cast (ham x y ▸ (hb x y).2 : (amounts x y : ℤ) ≤ _)
    balance x := by
      have he := f.balance x
      zify at he ⊢
      simp only [ham,Finset.sum_add_distrib]
      have hdb := f.delta_balanced hG (q:=q) hq x
      omega
  }

theorem cancelCycle_amount (hG : Acyclic G) {z : Vertex V} (q : DWalk z z)
    (hq : Allowed f.residual q) (hcount : ∀ x y, traverse q x y ≤ 1)
    {x y : Vertex V} (he : edge G x y) :
    (f.cancelCycle hG q hq hcount).amount x y =
      ((f.amount x y : ℤ)+((traverse q x y : ℤ)-traverse q y x)).toNat := by
  classical
  change ((f.amount x y : ℤ)+delta (G:=G) q x y).toNat = _
  simp only [delta,ite_eq_left he]

theorem cancelCycle_totalCost (hG : Acyclic G) {z : Vertex V} (q : DWalk z z)
    (hq : Allowed f.residual q) (hcount : ∀ x y, traverse q x y ≤ 1) :
    (f.cancelCycle hG q hq hcount).totalCost = f.totalCost + weight (residualPrice G) q := by
  have ham (x y : Vertex V) :
      ((f.cancelCycle hG q hq hcount).amount x y : ℤ) = (f.amount x y : ℤ)+delta (G:=G) q x y :=
    Int.toNat_of_nonneg (f.update_bounds hG hq hcount x y).1
  simp only [totalCost,ham,add_mul,Finset.sum_add_distrib,delta_cost]

private theorem cycle_nonnegative (hG : Acyclic G) (hf : f.IsMinCost) :
    NonnegativeCycles f.residual (residualPrice G) := by
  intro z u h p hp hq
  let q : DWalk z z := .cons h p
  let g := f.cancelCycle hG q hq (traverse_simple_cycle_le_one h p hp)
  have ho := hf g
  rw [show g.totalCost = _ from f.cancelCycle_totalCost hG q hq (traverse_simple_cycle_le_one h p hp)] at ho
  change 0 ≤ weight (residualPrice G) q
  omega

/-- Residual price inequalities certify optimality for the split flow. -/
theorem priceCertificate_of_residual_constraints (hG : Acyclic G) (price : Vertex V → ℤ)
    (hp : ∀ x y, f.residual x y → price y ≤ price x + residualPrice G x y) :
    f.PriceCertificate price := by
  classical
  intro x y
  constructor
  · intro h
    have he := f.edge_of_room h
    have hw := hp x y (Or.inl h)
    simp only [residualPrice,arcPrice,ite_eq_left he,ite_eq_right (edge_not_reverse hG he),sub_zero] at hw
    unfold reducedCost
    omega
  · intro h
    have he := f.edge_of_positive h
    have hw := hp y x (Or.inr h)
    simp only [residualPrice,arcPrice,ite_eq_left he,ite_eq_right (edge_not_reverse hG he),zero_sub] at hw
    unfold reducedCost
    omega

/-- An optimum's bounded residual prices have attaining simple walks. -/
theorem exists_attained_residual_prices (hG : Acyclic G) (hf : f.IsMinCost) :
    ∃ price : Vertex V → ℤ,
      (∀ x, -(Fintype.card (Vertex V) : ℤ) ≤ price x ∧ price x ≤ 0) ∧
      (∀ x y, f.residual x y → price y ≤ price x + residualPrice G x y) ∧
      ∀ v, ∃ u, ∃ p : DWalk u v, Allowed f.residual p ∧ p.IsPath ∧ weight (residualPrice G) p = price v := by
  classical
  have hcost (x y : Vertex V) : -1 ≤ cost x y ∧ cost x y ≤ 0 := by
    unfold cost
    split <;> omega
  have hmin (x y : Vertex V) (_ : f.residual x y) :
      (-1 : ℤ) ≤ residualPrice G x y := by
    have hx := hcost x y
    have hy := hcost y x
    unfold residualPrice arcPrice
    split_ifs <;> omega
  have hloop (x : Vertex V) (_ : f.residual x x) : 0 ≤ residualPrice G x x := by
    simp [residualPrice]
  obtain ⟨price,hbp,hp,ha⟩ := exists_bounded_attained_price f.residual (residualPrice G)
    (f.cycle_nonnegative hG hf) 1 hmin hloop
  exact ⟨price,fun x => by simpa only [Nat.cast_one,neg_mul,one_mul] using hbp x,hp,ha⟩

/-- Every integral optimum on the split DAG admits prices of word-sized
magnitude satisfying its reduced-cost certificate. -/
theorem exists_bounded_prices (hG : Acyclic G) (hf : f.IsMinCost) :
    ∃ price : Vertex V → ℤ, f.PriceCertificate price ∧
      ∀ x, -(Fintype.card (Vertex V) : ℤ) ≤ price x ∧ price x ≤ 0 := by
  obtain ⟨price,hbound,hc,_⟩ := f.exists_attained_residual_prices hG hf
  exact ⟨price,f.priceCertificate_of_residual_constraints hG price hc,hbound⟩

end GreedyShortcuts.ChainCoverFlow.Flow
