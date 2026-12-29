import Better.Local
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}

/-- Data supplied by initialization. The paper's scale β is b³. D bounds
the dilation of Lemma 13. F accounts for the loss in Theorem 15. -/
structure Initial (G H : SimpleGraph V) (a b D E K F Q₀ Z : ℕ) where
  C : Finset V
  B : Set (V × ℕ)
  R : V → ℕ
  err : V → ℕ
  sub : H ≤ G
  size : H.edgeSet.ncard ≤ (1+K*E)*(4^a*Fintype.card V)
  mass : ∑ v ∈ C, (ball G v (2*R v)).card ≤ 4^a*Fintype.card V
  radius : ∀ v ∈ C, b^3 ≤ R v ∧ R v ≤ 2*(b^3*D)
  volume : ∀ v ∈ C, b^3*Q₀ ≤ 64*(ball G v (2*R v)).card
  cover : ∀ x, (∃ v ∈ C, x ∈ ball G v (R v)) ∨ ¬Free G B x
  guardB : ∀ c r, (c,r) ∈ B → LayerExact G H c r
  cheapB : Cheap G H B (8*(b^3*D))
  cheapC : ∀ v ∈ C, ∀ u ∈ ball G v (2*R v), ∀ z ∈ ball G v (2*R v),
    H.edist u z ≤ ↑(8*(b^3*D) : ℕ)
  approx : ∀ v ∈ C, Local G H (ball G v (2*R v)) (err v)
  scaled : ∀ v ∈ C, err v * Z ≤ 8*F*(ball G v (2*R v)).card

theorem scale_volume {M R : ℕ} (hb : 0 < b) (rad : b^3 ≤ R) (big : R^2*Q₀ ≤ 16*M*b^3) :
    b^3*Q₀ ≤ 64*M := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hb 3)
  calc
    _ = (b^3)^2*Q₀ := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left rad 2)).trans
      (big.trans (Nat.mul_le_mul_right _ (by omega)))

theorem scale_error {M e : ℕ} (hZ : Z^2 ≤ b^3*Q₀*E) (big : b^3*Q₀ ≤ 64*M) (er : e^2*E ≤ F^2*M) :
    e*Z ≤ 8*F*M := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ ≤ e^2*E * (b^3*Q₀) := by rw [mul_pow]; exact (Nat.mul_le_mul_left _ hZ).trans (by ring_nf; exact le_rfl)
    _ ≤ _ := (Nat.mul_le_mul er big).trans (by ring_nf; exact le_rfl)

theorem install (G : SimpleGraph V) (v : V) (r : ℕ)
    (hb : 0 < b) (bd : Batch.{u} K E b Q₀) (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ (J : SimpleGraph V) (e : ℕ), J ≤ G ∧
      J.edgeSet.ncard ≤ (1+K*E)*(ball G v (2*r)).card ∧
      (∀ x ∈ ball G v (2*r), ∀ y ∈ ball G v (2*r), J.edist x y ≤ ↑(4*r)) ∧
      (if b^3*Q₀ ≤ 64*(ball G v (2*r)).card ∨ r^2*Q₀ ≤ 16*(ball G v (2*r)).card*b^3 then
        Local G J (ball G v (2*r)) e ∧ e^2*E ≤ F^2*(ball G v (2*r)).card
       else ∃ s, r < s ∧ s ≤ 2*r ∧ LayerExact G J v s) := by
  classical
  let M := (ball G v (2*r)).card
  obtain ⟨T,le,tc,treeDist⟩ := tree G v (2*r)
  have join (J : SimpleGraph V) (sub : J ≤ G) (cost : J.edgeSet.ncard ≤ K*E*M) :
      T ⊔ J ≤ G ∧ (T ⊔ J).edgeSet.ncard ≤ (1+K*E)*M ∧
      ∀ x ∈ ball G v (2*r), ∀ y ∈ ball G v (2*r), (T ⊔ J).edist x y ≤ ↑(4*r) := by
    refine ⟨sup_le le sub,?_,?_⟩
    · rw [SimpleGraph.edgeSet_sup,add_mul,one_mul]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add tc cost)
    intro x hx y hy
    apply (SimpleGraph.edist_anti (show T ≤ T ⊔ J from le_sup_left)).trans
    have xdist : T.edist x v ≤ ↑(2*r) := by
      rw [SimpleGraph.edist_comm,treeDist x hx]
      exact in_ball.mp hx
    have ydist := (treeDist y hy).le.trans (in_ball.mp hy)
    exact combine xdist ydist (by omega)
  by_cases big : b^3*Q₀ ≤ 64*(ball G v (2*r)).card ∨ r^2*Q₀ ≤ 16*(ball G v (2*r)).card*b^3
  · obtain ⟨J,e,sub,cost,er,app⟩ := large_local inner G (ball G v (2*r))
    obtain ⟨j,k,dist⟩ := join J sub cost
    refine ⟨T ⊔ J,e,j,k,dist,?_⟩
    rw [ite_eq_left big]
    exact ⟨fun u w => (SimpleGraph.edist_anti le_sup_right).trans (app u w),er⟩
  · obtain ⟨s,rs,sr,thin⟩ := (scaled_layer G v r b Q₀ hb).resolve_left (fun h => big (Or.inr h))
    obtain ⟨J,sub,cost,gd⟩ := bottleneck_local hb bd (by
      have h : ¬ b^3*Q₀ ≤ 64*(ball G v (2*r)).card := fun t => big (Or.inl t)
      have m := card_le_card (ball_mono (G := G) (x := v) sr)
      omega) thin
    have m : (ball G v s).card ≤ M := card_le_card (ball_mono sr)
    obtain ⟨j,k,dist⟩ := join J sub (cost.trans (Nat.mul_le_mul_left _ m))
    refine ⟨T ⊔ J,0,j,k,dist,?_⟩
    rw [ite_eq_right big]
    exact ⟨s,rs,sr,fun u w hu hw => (SimpleGraph.edist_anti le_sup_right).trans (gd u w hu hw)⟩

/-- Lemma 16 and the metric invariants used in completion. -/
theorem lemma_sixteen (G : SimpleGraph V) (ha : 0 < a) (hZ : Z^2 ≤ b^3*Q₀*E)
    (dil : ∀ d : ℕ, d^a ≤ Fintype.card V → d ≤ D)
    (hb : 0 < b) (bd : Batch.{u} K E b Q₀) (inner : Internal.{u} (Fintype.card V) K F E) :
    ∃ H : SimpleGraph V, Nonempty (Initial G H a b D E K F Q₀ Z) := by
  classical
  obtain ⟨S,R,rad,cover,mass⟩ := lemma_thirteen G (b^3) a ha
  choose J err hJ using fun v => install G v (R v) hb bd inner
  let H := ⨆ v ∈ S, J v
  let big := fun v => b^3*Q₀ ≤ 64*(ball G v (2*R v)).card ∨ (R v)^2*Q₀ ≤ 16*(ball G v (2*R v)).card*b^3
  let C := S.filter big
  let B : Set (V × ℕ) := {p | p.1 ∈ S ∧ R p.1 < p.2 ∧ p.2 ≤ 2*R p.1 ∧ LayerExact G (J p.1) p.1 p.2}
  have le (v) (hv : v ∈ S) : J v ≤ H := le_iSup₂_of_le v hv le_rfl
  have radii (v) (hv : v ∈ S) : b^3 ≤ R v ∧ R v ≤ 2*(b^3*D) := by
    obtain ⟨d,hd,dt,r⟩ := rad v hv
    rw [r]
    exact ⟨(Nat.le_mul_of_pos_right _ hd).trans (by omega),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dil d dt))⟩
  have cheap (v) (hv : v ∈ S) (x) (hx : x ∈ ball G v (2*R v)) (y)
      (hy : y ∈ ball G v (2*R v)) : H.edist x y ≤ ↑(8*(b^3*D) : ℕ) := by
    have upper := (radii v hv).2
    exact (SimpleGraph.edist_anti (le v hv)).trans (((hJ v).2.2.1 x hx y hy).trans
      (ENat.natCast_le_natCast.mpr (by omega)))
  have good (v) (hv : v ∈ C) : Local G (J v) (ball G v (2*R v)) (err v) ∧
      (err v)^2*E ≤ F^2*(ball G v (2*R v)).card := by
    have z := (hJ v).2.2.2
    rw [ite_eq_left (mem_filter.mp hv).2] at z
    exact z
  have volume (v) (hv : v ∈ C) : b^3*Q₀ ≤ 64*(ball G v (2*R v)).card :=
    Or.elim (mem_filter.mp hv).2 id (scale_volume hb (radii v (mem_filter.mp hv).1).1)
  refine ⟨H,⟨⟨C,B,R,err,iSup₂_le (fun v _ => (hJ v).1),?_,?_,
    fun v hv => radii v (mem_filter.mp hv).1,volume,?_,?_,?_,
    fun v hv => cheap v (mem_filter.mp hv).1,?_,
    fun v hv => scale_error hZ (volume v hv) (good v hv).2⟩⟩⟩
  · apply (union_bound S J).trans
    apply le_trans _ (Nat.mul_le_mul_left _ mass)
    rw [mul_sum]
    exact sum_le_sum (fun v _ => (hJ v).2.1)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans mass
  · intro x
    obtain ⟨v,hv,hx⟩ := cover x
    by_cases h : big v
    · exact Or.inl ⟨v,mem_filter.mpr ⟨hv,h⟩,hx⟩
    right
    intro free
    have z := (hJ v).2.2.2
    rw [ite_eq_right h] at z
    obtain ⟨s,lo,hi,exactS⟩ := z
    exact free v s ⟨hv,lo,hi,exactS⟩ ((in_ball.mp hx).trans_lt (by exact_mod_cast lo))
  · intro v r h u w hu hw
    exact (SimpleGraph.edist_anti (le v h.1)).trans (h.2.2.2 u w hu hw)
  · intro v r h x hx y hy
    exact cheap v h.1 x (ball_mono h.2.2.1 hx) y (ball_mono h.2.2.1 hy)
  · intro v hv x y
    exact (SimpleGraph.edist_anti (le v (mem_filter.mp hv).1)).trans ((good v hv).1 x y)
end Better.Balls
