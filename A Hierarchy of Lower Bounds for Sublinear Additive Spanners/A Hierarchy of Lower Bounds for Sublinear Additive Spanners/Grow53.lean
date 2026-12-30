import Slots53
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Hierarchy.Upper Fintype Finset Filter
variable {m k a b n x y C i j q : ℕ}

theorem obtainModel (hg : 0<γ) (hc : 0<C) (ht : γ+1≤t)
    (lo : (2*C*t)^γ ≤ n) (hi : n ≤ (4*C*t)^γ)
    (depth : a+b+1=γ) (G : SimpleGraph (Fin n))
    (g : ↑(2*γ+2:ℕ) ≤ G.egirth) (deg : ∀ z, n≤(C*G.degree z)^γ) (l : ℕ) :
    ∃ q, Model l γ 0 n (t^(b+1)) (t^(a+1)) q ∧ t^(γ+1) ≤ q*tax γ C := by
  have pos : 0<t := by omega
  obtain ⟨u,v,w,j⟩ := requirements hg hc ht lo hi depth
  obtain ⟨S,T,s,r,d⟩ := slots u
  have p : t^γ≤n := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _).trans lo
  have e : Tall (input G) γ := g
  have m := host e (by rw [Fintype.card_fin];exact lt_of_lt_of_le (by positivity) p)
    (ready hg hc ht lo deg) depth d
    (C:=reserve γ C) (D:=reserve γ C) (c:=fee γ C)
    (by rwa [s,Fintype.card_fin]) (by rwa [r,Fintype.card_fin])
    (by unfold fee;positivity) (by rwa [Fintype.card_fin,s,r]) l
  rw [s,r,Fintype.card_fin] at m
  obtain ⟨q,y,z⟩ := m
  refine ⟨q,y,?_⟩
  rw [pow_succ]
  apply le_trans ((Nat.mul_le_mul_right _ p).trans z)
  unfold tax
  exact le_of_eq (by ring)

def envelope (γ h k : ℕ) := High.cost γ (h+10) k
def portsExp (γ h : ℕ) : ℕ → ℕ
  | 0 => (γ+1)*(h+1)
  | k+1 => 2*(portsExp γ h k+6)

theorem compareExp (hg : 0<γ) (h k : ℕ) :
    High.demand γ h k ≤ portsExp γ h k ∧
    portsExp γ h k+6 ≤ High.width γ (h+10) k := by
  induction k with
  | zero =>
    simp only [portsExp,High.demand,High.width,High.left,High.right,pow_zero,mul_one]
    constructor <;> nlinarith
  | succ k ih =>
    rw [portsExp,High.width,High.dem_step]
    omega

def budgetExp (γ h k : ℕ) := 2*portsExp γ h k + k+5

theorem prevExp (γ h k : ℕ) :
    budgetExp γ h k ≤ budgetExp γ h (k+1) := by
  unfold budgetExp;rw [portsExp];omega

theorem initialCase (hg : 0<γ) (hc : 0<C) (depth : a+b+1=γ)
    (H : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      ↑(2*γ+2:ℕ) ≤ G.egirth ∧ ∀ z, n≤(C*G.degree z)^γ) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, ∃ n x y q,
      Model l γ 0 n (m^x) (m^y) q ∧ x+y=portsExp γ h 0 ∧
      n≤m^envelope γ h 0 ∧ m^High.demand γ h 0≤q := by
  obtain ⟨N,g⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (γ+1),
    eventually_ge_atTop ((2*C)^γ),eventually_ge_atTop (tax γ C)] with m v u c w
  intro l
  have pos : 0<m := by omega
  let t := m^(h+1)
  let n := (2*C*t)^γ
  have a1 : m≤t := Nat.le_self_pow (by omega) _
  have b1 : t≤n := (Nat.le_mul_of_pos_left _ (show 0<2*C by omega)).trans (Nat.le_self_pow hg.ne' _)
  obtain ⟨G,z,e⟩ := g n (v.trans (a1.trans b1))
  obtain ⟨q,d,f⟩ := obtainModel hg hc (u.trans a1) (n:=n) le_rfl
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _) depth G z e l
  unfold t at d f
  rw [← pow_mul,← pow_mul] at d
  rw [← pow_mul] at f
  refine ⟨_,_,_,_,d,?_,?_,?_⟩
  · rw [portsExp,← mul_add,show b+1+(a+1)=γ+1 by omega,mul_comm]
  · unfold n t envelope
    rw [mul_pow,← pow_mul,High.cost,High.left,pow_succ m]
    rw [mul_comm ((2*C)^γ)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right pos (by nlinarith)) c
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right pos (by unfold High.demand;simp;nlinarith :
    High.demand γ h 0+1 ≤ (h+1)*(γ+1))).trans (f.trans (Nat.mul_le_mul_left _ w))
end Tower
end
