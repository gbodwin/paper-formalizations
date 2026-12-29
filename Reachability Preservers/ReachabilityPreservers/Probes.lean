import ReachabilityPreservers.FlowWeights

namespace ReachabilityPreservers.Network
open Finset FM Cert
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}
  {z : Dual V} {e p : Edge V}

def probe (v : Var V) (r : ℚ) : Table V := fun w => if w=v then r else 0

theorem ok (v : Var V) {r : ℚ} (h : 0 ≤ r) : Sat (domain G Q d) (probe v r) :=
  domain_iff.mpr fun _ _ => by unfold probe;split <;> simp [h]

theorem cap (w : Weights G z) (Q : Graph V) (d : ℕ) (e : Edge V) (r : ℚ) :
    ∑ p ∈ Q, account G d z (probe (.cap e) r) p = (∑ p ∈ Q, z.price p e)*r := by
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [account,collect]
  by_cases h : e ∈ arcs G
  · simp [flow,budget,probe,mul_ite,h]
  simp [flow,budget,probe,mul_ite,h,w.outside p e h]

theorem val (G : Graph V) (m : p ∈ Q) (d : ℕ) (z : Dual V) (r : ℚ) :
    ∑ q ∈ Q, account G d z (probe (.val p) r) q =
      (2*z.reward-z.penalty p+(z.pot p 0 p.1-z.pot p d p.2))*r := by
  rw [sum_eq_single_of_mem p m]
  · rw [account,collect]
    simp [flow,budget,probe,add_mul]
  intro q _ h
  rw [account,collect]
  simp [flow,budget,probe,h]

theorem arc (w : Weights G z) (m : p ∈ Q) {i : ℕ} (l : i ∈ range d)
    (a : e.1 = e.2 ∨ e ∈ G) (r : ℚ) :
    ∑ q ∈ Q, account G d z (probe (.arc p i e) r) q =
      (z.pot p (i+1) e.2-z.pot p i e.1-z.price p e)*r := by
  rw [sum_eq_single_of_mem p m]
  · have f (j : ℕ) (b : Edge V) : flow G (probe (.arc p i e) r) p j b =
        if b=e then if j=i then r else 0 else 0 := by
      by_cases h : b=e
      · subst b; simp [flow,probe,a]
      simp [flow,probe,h]
    rw [account,collect]
    have b : (∑ t ∈ arcs G, z.price p t * budget G d (p,t) (probe (.arc p i e) r)) =
        -(z.price p e*r) := by
      by_cases h : e ∈ arcs G
      · rw [sum_eq_single_of_mem e h]
        · simp [budget,f,l,probe]
        intro j _ n
        simp [budget,f,n,probe]
      rw [w.outside p e h,zero_mul,neg_zero]
      exact sum_eq_zero fun j n => by simp [budget,f,show j ≠ e from ne_of_mem_of_not_mem n h,probe]
    rw [b]
    simp [f,probe,mul_ite,l]
    ring
  intro q _ h
  rw [account,collect]
  simp [flow,budget,probe,h]

theorem slope {u v c : ℚ} (h : ∀ r : ℚ, 0 ≤ r → c + u*r ≤ v*r) : u ≤ v := by
  by_contra! e
  have b := h 0 le_rfl
  have a := sub_pos.mpr e
  have k := h ((1-c)/(u-v)) (div_nonneg (by linarith) a.le)
  have o := mul_div_cancel₀ (1-c) a.ne'
  linarith
end ReachabilityPreservers.Network
