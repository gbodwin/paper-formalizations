import Hierarchy.HighOracle
import Hierarchy.HighScale
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Fintype Filter
noncomputable section
variable {γ h m r k : ℕ}

theorem split_width (γ h k : ℕ) :
    width γ h k = demand γ h k + width γ 0 k := by
  induction k with
  | zero => simp only [width,demand,left,right,pow_zero];ring
  | succ k ih => rw [width,width,dem_step,ih];ring

theorem split_cost (hg : 0 < γ) (h k : ℕ) :
    cost γ h k = den γ k*h + cost γ 0 k := by
  induction k with
  | zero => simp [cost,left,den,mul_comm]
  | succ k ih =>
    have hd : den γ (k+1) = den γ k + (γ+1)*2^k := by
      rw [next_den]
      have := denPositive hg k
      unfold den at *
      omega
    rw [cost,cost,ih,split_width γ h k,hd]
    unfold demand
    ring

theorem cost_pos (γ h k : ℕ) : 0 < cost γ h k := by
  cases k <;> rw [cost] <;> first | omega | unfold left;omega

theorem choose {α : ℝ} (hg : 0 < γ) (hα : α < 1+1/(den γ k:ℝ)) :
    ∃ h : ℕ, 0 < h ∧ α*cost γ h k < demand γ h k := by
  have hp : 0 < (den γ k:ℝ) := by exact_mod_cast denPositive hg k
  have s := (lt_div_iff₀ hp).mp (show α-1 < 1/(den γ k:ℝ) by linarith)
  have t : 0 < (den γ k:ℝ)+1-α*den γ k := by linarith
  obtain ⟨h,m⟩ := exists_nat_gt (max 0 (α*cost γ 0 k / ((den γ k:ℝ)+1-α*den γ k)))
  rw [max_lt_iff] at m
  have q := (div_lt_iff₀ t).mp m.2
  have e : (γ+1)*2^k = den γ k+1 := by
    have := denPositive hg k
    unfold den at *
    omega
  refine ⟨h,by exact_mod_cast m.1,?_⟩
  rw [demand,e,split_cost hg]
  push_cast
  linarith

theorem exact_n (hg : 0 < γ) (gc : Conjecture γ) (hr : 2*γ+2 ≤ r)
    {α : ℝ} (hα : α < 1+1/(den γ k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, f (len γ r k) < ((len γ r k+2*r^k:ℕ):ℝ) →
      ∀ s, Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨h,hh,hb⟩ := choose hg hα
  obtain ⟨N,hN⟩ := eventually_atTop.mp (family hg gc hr h k)
  obtain ⟨η,hη,E⟩ := round_scale (cost_pos γ h k) (show 0 < demand γ h k by
    unfold demand; positivity) (by decide : 0 < 1) hb
  filter_upwards [E,(power_growth hη).eventually (eventually_ge_atTop ((N:ℝ)+1))] with n e a
  obtain ⟨m,cap,large,u⟩ := e
  have hm := u (N+1) (by push_cast;exact a)
  rw [pow_one] at hm
  obtain ⟨P,Q,V,fp,fq,fv,B,g,_,c,l,_⟩ := hN m (by omega)
  have hp : 0 < m := by omega
  have hn : Nonempty Q := card_pos_iff.mp (lt_of_lt_of_le (by positivity) l)
  have : Nonempty V := ⟨B.atPort (Classical.choice hn) false⟩
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin]; exact c.trans cap)
  intro f hf s O
  exact large.trans (by exact_mod_cast l.trans (lower_bits B g ι O hf))
end
end Hierarchy.High
