import Growing29
import Cut56
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Hierarchy.Upper Finset Filter
variable [Fintype V]

def sphere54 (G : Graph V) (x : V) (d : ℕ) :=
  univ.filter fun y => G.simple.Reachable y x ∧ G.simple.dist y x=d

theorem sphereCount {G : Graph V} (g : Girth G γ) (hd : d≤γ)
    (deg : ∀ y, t+γ≤(nbr G univ y).card) (x : V) :
    t^d ≤ (sphere54 G x d).card := by
  have w : t^d ≤ (front G univ x d).card := by
    cases d with
    | zero => rw [pow_zero];exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,.nil,by simp,rfl⟩⟩
    | succ i =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_right _ ((show t≤t+γ by omega).trans (deg x))).trans
        (Upper.volume g (fun y _ => deg y) x (by omega))
  refine w.trans (card_le_card ?_)
  intro y e
  obtain ⟨_,p,h,u⟩ := mem_filter.mp e
  have r : G.simple.Reachable y x := ⟨p⟩
  obtain ⟨q,v⟩ := r.exists_walk_length_eq_dist
  have a : q.toPath.val.length ≤ q.length := q.length_bypass_le_length
  have j := SimpleGraph.dist_le p
  have k := Upper.unique g h q.toPath.property (by omega)
  rw [← k] at a
  exact mem_filter.mpr ⟨mem_univ _,r,by omega⟩

theorem observation54 (hg : 0<γ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph (Fin n), Girth G γ →
      (∀ y, c*(n:ℝ)^(1/(γ:ℝ)) ≤ (nbr G univ y).card) →
      ∀ d : ℕ, d≤γ → ∀ x,
      (c/2)^d*(n:ℝ)^((d:ℝ)/γ) ≤ (sphere54 G x d).card := by
  have lim := (tendsto_rpow_atTop (by positivity : 0<1/(γ:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lim.eventually (eventually_ge_atTop (2*(γ+1:ℝ)/c))] with n hn
  intro G g deg d hd x
  let z := (n:ℝ)^(1/(γ:ℝ))
  change 2*(γ+1:ℝ)/c≤z at hn
  have high := (div_le_iff₀ hc).mp hn
  let t := ⌈c/2*z⌉₊
  have up : (t:ℝ)<c/2*z+1 := Nat.ceil_lt_add_one (by unfold z;positivity)
  have e (y : Fin n) : t+γ ≤ (nbr G univ y).card := by
    have p : c*z≤(nbr G univ y).card := deg y
    have r : (t:ℝ)+γ≤(nbr G univ y).card := by linarith
    exact_mod_cast r
  have j := sphereCount g hd e x
  calc
    _ = (c/2*z)^d := by
      rw [mul_pow,show (d:ℝ)/γ=1/(γ:ℝ)*d by ring,Real.rpow_mul_natCast (by positivity)]
    _ ≤ (t:ℝ)^d := pow_le_pow_left₀ (by unfold z;positivity) (Nat.le_ceil _) _
    _ ≤ _ := by exact_mod_cast j
end Tower
end
