import ReachabilityPreservers.FlowPrimal

namespace ReachabilityPreservers.Cert
open Finset Rounding Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : LP V}
    {p : V × V}

/-- Per-commodity edge prices are shared across layers. The potential and
all multipliers are exact rationals. Only the potentials may be signed. -/
structure Dual (V : Type*) where
  reward : ℚ
  penalty : V × V → ℚ
  price : V × V → V × V → ℚ
  pot : V × V → ℕ → V → ℚ

def Dual.amount (z : Dual V) (Q : Graph V) :=
  z.reward * Q.card - ∑ p ∈ Q, z.penalty p

set_option synthInstance.maxSize 1024 in
def Dual.good (z : Dual V) (G Q : Graph V) (d : ℕ) : Bool :=
  decide (0 ≤ z.reward ∧ (∀ e ∈ G, (∑ p ∈ Q, z.price p e) ≤ 1) ∧
    ∀ p ∈ Q, 0 ≤ z.penalty p ∧
      2*z.reward ≤ z.pot p d p.2 - z.pot p 0 p.1 + z.penalty p ∧
      (∀ e ∈ G, 0 ≤ z.price p e ∧ (e.1 = e.2 → z.price p e = 0)) ∧
      (∀ i ∈ range d, ∀ u v, u = v ∨ (u,v) ∈ G →
        z.pot p (i+1) v - z.pot p i u ≤ if (u,v) ∈ G then z.price p (u,v) else 0))

def mass (b : V → ℕ) (f : V → ℚ) := ∑ v, (b v : ℚ)*f v

theorem mass_point (s : V) (a : ℕ) (f : V → ℚ) : mass (point s a) f = a*f s := by
  unfold mass
  rw [sum_eq_single s]
  · simp [point]
  · intro v _ n; simp [point,n]
  simp

theorem step {a b : V → ℕ} {f : V × V → ℕ} (h : Transit G a b f)
    (u v : V → ℚ) (c : V × V → ℚ)
    (l : ∀ i j, i = j ∨ (i,j) ∈ G → v j - u i ≤ if (i,j) ∈ G then c (i,j) else 0) :
    mass b v - mass a u ≤ ∑ e ∈ G, (f e : ℚ)*c e := by
  have out : mass a u = ∑ e : V × V, (f e : ℚ)*u e.1 := by
    rw [mass,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [← h.send,Nat.cast_sum,sum_mul]
  have inc : mass b v = ∑ e : V × V, (f e : ℚ)*v e.2 := by
    rw [mass,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← h.receive,Nat.cast_sum,sum_mul]
  have expand : (∑ e ∈ G, (f e : ℚ)*c e) =
      ∑ e : V × V, if e ∈ G then (f e : ℚ)*c e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [inc,out,← sum_sub_distrib,expand]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases z : f (i,j) = 0
  · simp [z]
  rw [← mul_sub]
  simpa only [mul_ite,mul_zero] using mul_le_mul_of_nonneg_left
    (l i j (h.arcs i j (Nat.pos_of_ne_zero z))) (Nat.cast_nonneg (α := ℚ) (f (i,j)))

theorem route (h : Commodity G d x p) (f : ℕ → V → ℚ) (c : V × V → ℚ)
    (costs : ∀ e ∈ G, 0 ≤ c e ∧ (e.1 = e.2 → c e = 0))
    (l : ∀ i ∈ range d, ∀ u v, u = v ∨ (u,v) ∈ G →
        f (i+1) v - f i u ≤ if (u,v) ∈ G then c (u,v) else 0) :
    (x.value p : ℚ)*(f d p.2 - f 0 p.1) ≤ ∑ e ∈ G, (x.cap e : ℚ)*c e := by
  let E := fun i => mass (x.pos p i) (f i)
  have s : (∑ i ∈ range d, (E (i+1) - E i)) ≤
      ∑ i ∈ range d, ∑ e ∈ G, (x.flux p i e : ℚ)*c e := by
    exact sum_le_sum fun i m => step (h.move i (mem_range.mp m)) _ _ _ (l i m)
  rw [sum_range_sub,sum_comm] at s
  unfold E at s
  rw [h.start,h.finish,mass_point,mass_point,← mul_sub] at s
  refine s.trans (sum_le_sum fun e m => ?_)
  rw [← sum_mul,← Nat.cast_sum]
  by_cases ne : e.1 = e.2
  · rw [(costs e m).2 ne,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.load e m ne)) (costs e m).1

variable {z : Dual V}

set_option synthInstance.maxSize 1024 in
theorem lower (h : x.Feasible G Q d) (ok : z.good G Q d = true) :
    z.amount Q*x.scale ≤ x.cost G := by
  rw [Dual.good,decide_eq_true_eq] at ok
  obtain ⟨nonneg,bud,valid⟩ := ok
  have total : (Q.card:ℚ)*x.scale ≤ 2*∑ p ∈ Q, (x.value p:ℚ) := by exact_mod_cast h.half
  have pay (p) (m : p ∈ Q) :
      2*z.reward*(x.value p:ℚ) - z.penalty p*x.scale ≤ ∑ e ∈ G, (x.cap e:ℚ)*z.price p e := by
    obtain ⟨a,b,c,l⟩ := valid p m
    have y := h.flows p m
    refine le_trans ?_ (route y (z.pot p) (z.price p) c l)
    have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr y.bound) a
    linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℚ) (x.value p))]
  calc
    _ ≤ z.reward*(2*∑ p ∈ Q, (x.value p:ℚ)) - (∑ p ∈ Q, z.penalty p)*x.scale := by
      rw [Dual.amount,sub_mul,mul_assoc]
      exact sub_le_sub (mul_le_mul_of_nonneg_left total nonneg) le_rfl
    _ = ∑ p ∈ Q, (2*z.reward*(x.value p:ℚ) - z.penalty p*x.scale) := by
      rw [← mul_assoc,mul_comm z.reward,mul_sum,sum_mul,sum_sub_distrib]
    _ ≤ ∑ p ∈ Q, ∑ e ∈ G, (x.cap e:ℚ)*z.price p e := sum_le_sum pay
    _ ≤ _ := by
      rw [sum_comm,LP.cost,Nat.cast_sum]
      apply sum_le_sum
      intro e m
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (bud e m)

def flowCheck (G Q : Graph V) (d : ℕ) (x : LP V) (z : Dual V) : Bool :=
  primal G Q d x && z.good G Q d && decide ((x.cost G:ℚ) = z.amount Q*x.scale)

theorem flow_optimal (ok : flowCheck G Q d x z = true) : x.Optimal G Q d := by
  simp only [flowCheck,Bool.and_eq_true,primal_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,e⟩ := ok
  refine ⟨a,fun y m => ?_⟩
  have t : (x.cost G:ℚ)*y.scale ≤ (y.cost G:ℚ)*x.scale := by
    rw [e,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (lower m b) (Nat.cast_nonneg _)
  exact_mod_cast t

/-- No witness is needed on an infeasible input. -/
def flowAccept (G Q : Graph V) (d : ℕ) (x : LP V) (z : Dual V) : Bool :=
  decide (2*(closePairs G Q d).card < Q.card) || flowCheck G Q d x z

theorem flow_sound (ok : flowAccept G Q d x z = true) (m : ∃ y : LP V, y.Feasible G Q d) :
    x.Optimal G Q d := by
  rw [flowAccept,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact flow_optimal (ok.resolve_left (not_lt.mpr (can_flow.mp m)))
end ReachabilityPreservers.Cert
