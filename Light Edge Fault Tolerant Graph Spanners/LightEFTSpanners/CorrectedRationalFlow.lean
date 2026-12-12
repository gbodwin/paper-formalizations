import LightEFTSpanners.CorrectedRelativePairs

/-! Rational flow/cut duality for one endpoint pair. Denominator
clearing is an existence argument only. Iterating in the scaled demand
is not an efficient algorithm for binary rational capacities. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset ConnectivityCuts
variable {n : ℕ}

def capQ (G : SimpleGraph (V n)) [DecidableRel G.Adj] (x : Sym2 (V n) → ℚ)
    (u v : V n) := if G.Adj u v then x s(u,v) else 0

structure Shipment (G : SimpleGraph (V n)) [DecidableRel G.Adj] (x : Sym2 (V n) → ℚ)
    (a b : V n) (k : ℕ) (y : V n → V n → ℚ) : Prop where
  skew : ∀ u v, y u v = -y v u
  cap : ∀ u v, y u v ≤ capQ G x u v
  balance : ∀ u, ∑ v, y u v = (k:ℚ)*((point a u:ℚ)-(point b u:ℚ))

theorem clear_denoms {ι : Type*} [Fintype ι] (x : ι → ℚ) (hx : ∀ e, 0 ≤ x e) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : ι → ℕ, ∀ e, (w e:ℚ) = D*x e := by
  let D := ∏ e, (x e).den
  have hd : 0 < D := prod_pos (fun e _ => (x e).den_pos)
  have hm : ∀ e, (x e).den ∣ D := fun e => dvd_prod_of_mem (fun i => (x i).den) (mem_univ e)
  choose t ht using hm
  refine ⟨D,hd,fun e => t e * (x e).num.toNat,?_⟩
  intro e
  have hn : ((x e).num.toNat:ℚ) = ((x e).num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hx e))
  have he : ((x e).num:ℚ) = x e * (x e).den :=
    (div_eq_iff (by exact_mod_cast (x e).den_ne_zero : ((x e).den:ℚ) ≠ 0)).mp
      (Rat.num_div_den (x e))
  rw [Nat.cast_mul,hn,he,ht,Nat.cast_mul]
  ring

variable (G : SimpleGraph (V n)) [DecidableRel G.Adj] (x : Sym2 (V n) → ℚ)
    (a b : V n) (k : ℕ)

theorem shipment_of_cuts (hx : ∀ e, 0 ≤ x e)
    (hc : ∀ S : Set (V n), a ∈ S → b ∉ S → (k:ℚ) ≤ ∑ e ∈ edges G S, x e) :
    ∃ y, Shipment G x a b k y := by
  obtain ⟨D,hD,w,hw⟩ := clear_denoms x hx
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  have hl : Lower (network G w) a b (D*k) := by
    rw [← reaches_iff,network_iff]
    intro S ha hb
    have ho := mul_le_mul_of_nonneg_left (hc S ha hb) hd.le
    rw [mul_sum] at ho
    simp_rw [← hw] at ho
    exact_mod_cast ho
  obtain ⟨z,hz⟩ := (lower_iff_feasible _ _ _ _).mp hl
  refine ⟨fun u v => (↑(atCell z u v) : ℚ)/D,?_,?_,?_⟩
  · intro u v
    rw [hz.skew u v,Int.cast_neg,neg_div]
  · intro u v
    have hh : (↑(atCell z u v) : ℚ) ≤ ((atCell (network G w) u v:ℕ):ℚ) := by
      exact_mod_cast hz.cap u v
    apply (div_le_iff₀ hd).mpr
    apply hh.trans
    simp only [network,at_cell,capQ]
    split <;> simp [hw,mul_comm]
  · intro u
    rw [← sum_div,← Int.cast_sum,hz.balance]
    push_cast
    field_simp

theorem shipment_cut {y : V n → V n → ℚ} (h : Shipment G x a b k y)
    (S : Finset (V n)) (ha : a ∈ S) (hb : b ∉ S) :
    (k:ℚ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, capQ G x u v := by
  have hzero : ∑ u ∈ S, ∑ v ∈ S, y u v = 0 := by
    have he : ∑ u ∈ S, ∑ v ∈ S, y u v = -(∑ u ∈ S, ∑ v ∈ S, y u v) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro u _
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun v _ => h.skew v u
    linarith
  have hf : ∑ u ∈ S, ∑ v ∈ Sᶜ, y u v = (k:ℚ) := by
    rw [← zero_add (∑ u ∈ S, ∑ v ∈ Sᶜ, y u v),← hzero,← sum_add_distrib]
    simp only [sum_add_sum_compl,h.balance,← mul_sum,sum_sub_distrib]
    simp [point,ha,hb]
  rw [← hf]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.cap u v

end LightEFTSpanners.Flow
