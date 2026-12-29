import ReachabilityPreservers.LayerSize
namespace ReachabilityPreservers.Network.Layer
open Finset Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}
  {y : LP V}

def normed (y : LP V) : Table V := fun i => (y.scale:ℚ)⁻¹ * numerators y i

theorem normed_flow {p : Edge V} (h : Commodity G d y p) {i} (l : i < d) (e : Edge V) :
    flow G (normed y) p i e = (y.scale:ℚ)⁻¹ * y.flux p i e := by
  rw [← cast_flow h l]
  simp [flow,normed,mul_ite]

theorem normalized (h : y.Feasible G Q d) : Valid G Q d (normed y) := by
  have z : (0:ℚ) < y.scale := by exact_mod_cast h.positive
  constructor
  · intro v _
    cases v <;> simp only [normed,numerators] <;> positivity
  · apply sub_nonneg.mpr
    change (Q.card:ℚ) ≤ 2*∑ p ∈ Q, ((y.scale:ℚ)⁻¹*y.value p)
    rw [← mul_sum,← Nat.cast_sum,← mul_assoc,mul_comm 2,mul_assoc,← div_eq_inv_mul]
    exact (le_div_iff₀ z).mpr (by exact_mod_cast h.half)
  · intro p m
    apply sub_nonneg.mpr
    change (y.scale:ℚ)⁻¹*y.value p ≤ 1
    rw [← div_eq_inv_mul]
    exact (div_le_one z).mpr (by exact_mod_cast (h.flows p m).bound)
  · rintro ⟨p,e⟩ m
    obtain ⟨mp,me⟩ := mem_product.mp m
    obtain ⟨g,n⟩ := mem_filter.mp me
    have u := h.flows p mp
    apply sub_nonneg.mpr
    calc
      _ = ∑ i ∈ range d, (y.scale:ℚ)⁻¹*y.flux p i e :=
        sum_congr rfl fun _ m => normed_flow u (mem_range.mp m) _
      _ ≤ _ := by
        rw [← mul_sum,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.load e g n)) (inv_nonneg.mpr z.le)
  rintro ⟨p,i,u⟩ m
  obtain ⟨mp,mu⟩ := mem_product.mp m
  have l : i ≤ d := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp mu).1)
  have a := h.flows p mp
  apply sub_eq_zero.mpr
  change incoming G (normed y) p i u = outgoing G d (normed y) p i u
  trans ((y.scale:ℚ)⁻¹*y.pos p i u)
  · cases i with
    | zero => simp [incoming,normed,a.start,point,numerators,mul_ite]
    | succ i =>
      simp only [incoming,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      rw [← (a.move i l).receive,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun _ _ => normed_flow a l _
  unfold outgoing
  split
  next g => rw [g,a.finish];simp [point,normed,numerators,mul_ite]
  next g =>
    have b : i < d := lt_of_le_of_ne l g
    rw [← (a.move i b).send,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun _ _ => (normed_flow a b _).symm

omit [LinearOrder V] [Fintype V] in
theorem normalized_cost (y : LP V) (G : Graph V) :
    objective G (normed y) = (y.cost G:ℚ)/y.scale := by
  simp only [objective,normed,numerators,LP.cost,Nat.cast_sum,div_eq_inv_mul,mul_sum]

theorem optimal {v : ℚ} (h : y.Feasible G Q d) (e : (y.cost G:ℚ) = y.scale*v)
    (m : ∀ w, (matrix G Q d).feasible w → v ≤ Short.val (matrix G Q d).c w) :
    y.Optimal G Q d := by
  refine ⟨h,fun a b => ?_⟩
  have r := copy G Q d (normed a)
  have t := m _ ((equivalence r).mpr (normalized b))
  rw [price_eq r,normalized_cost] at t
  have g : (0:ℚ) < a.scale := by exact_mod_cast b.positive
  have u : (y.cost G:ℚ)*a.scale ≤ (a.cost G:ℚ)*y.scale := by
    rw [e,mul_assoc,mul_comm (↑(a.cost G):ℚ)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ g).mp t) (Nat.cast_nonneg _)
  exact_mod_cast u
end ReachabilityPreservers.Network.Layer
