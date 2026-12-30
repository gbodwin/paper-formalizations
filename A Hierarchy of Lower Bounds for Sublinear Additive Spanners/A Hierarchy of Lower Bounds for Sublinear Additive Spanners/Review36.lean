import Hierarchy
set_option autoImplicit false

/- A separate consumer of the frozen project. The public distance statements
   use mathlib graphs and quantify the corrections before the graphs. -/
open Filter Topology
open scoped Classical
noncomputable section
namespace Review36

def h (k : ℕ) : ℝ :=
  ((3 * 2^(k-1) - (k+2) : ℕ) : ℝ) / ((2^(k+1)-1 : ℕ) : ℝ)

def size (n k r : ℕ) :=
  (n:ℝ)^(1 + 1 / ((2:ℝ)^(k+1)-1)) * (r:ℝ)^h k

/-- Explicit finite inequalities for the multiplicative and mixed clauses.
    The last two multiplicative inequalities bound the additive error. -/
structure Regimes (k r d e : ℕ) : Prop where
  two : 2^k ≤ d → 2^k * e ≤ 24 * 3^k * d
  three : 3^k ≤ d → e ≤ 8*(k+2)*d
  plateau : ∀ l, 4 ≤ l → l < k → l ≤ r → l^k ≤ d →
    l*e ≤ (4*l+104)*d
  large : ∀ l, k ≤ l → l ≤ r → l^k ≤ d → l*e ≤ (4*k+128)*d
  mixed : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (4*(k:ℝ)+10)/ε ≤ r →
    (e:ℝ) ≤ ε*d + ((4*(k:ℝ)+448)/ε)^(k-1)

def Covers {V : Type} (G S : SimpleGraph V) (k r : ℕ) (a b : ℕ → ℝ) :=
  S ≤ G ∧ ∀ x y, G.Reachable x y →
    S.Reachable x y ∧
    Regimes k r (G.dist x y) (S.dist x y - G.dist x y) ∧
    (G.dist x y ≤ r^k →
      (S.dist x y : ℝ) ≤ G.dist x y + a (G.dist x y) * (G.dist x y:ℝ)^(1-1/(k:ℝ))) ∧
    (r^k < G.dist x y →
      (S.dist x y : ℝ) ≤ G.dist x y + b (G.dist x y) * ((G.dist x y:ℝ)/r))

def Family (k r m c : ℕ) (a b : ℕ → ℝ) :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V →
  (∃ S : SimpleGraph V, Covers G S k r a b ∧
    (S.edgeFinset.card:ℝ) ≤ c*(2*(k:ℝ)+10)*size (Fintype.card V) k r) ∧
  (∃ S : (ℕ → Finset V) → SimpleGraph V, (∀ s, Covers G (S s) k r a b) ∧
    Hierarchy.Upper.Promote.chain (Hierarchy.Upper.Promote.schedule (Fintype.card V) k m) k
      (fun s => ((S s).edgeFinset.card:ℝ)) ≤
       (k+2:ℝ)*Fintype.card V + (k+6:ℝ)*(c*size (Fintype.card V) k r))

open Hierarchy.Upper
variable {k r m d e : ℕ}

theorem size_le (hk : 2 ≤ k) (hr : 4 ≤ r) (n : ℕ) :
    sizeTerm n k r ≤ 2*size n k r := by
  have hn : 0 ≤ hPower k := by unfold hPower; positivity
  have hp : (r:ℝ)+4 ≤ 2*(r:ℝ) := by
    have : (4:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have u := Real.rpow_le_rpow (by positivity) hp hn
  rw [Real.mul_rpow (by norm_num) (by positivity)] at u
  have v : (2:ℝ)^hPower k ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show hPower k ≤ 1 by linarith [h_lt (by omega : 1 ≤ k)])
  unfold sizeTerm size
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (u.trans (mul_le_mul_of_nonneg_right v (by positivity))) (by positivity)

theorem regimes (hk : 2 ≤ k) (hu : r ≤ m) (p : Profile k m 1 d e) :
    Regimes k r d e := by
  constructor
  · intro hd
    have g := p.two hd
    rw [pow_succ] at g
    linarith only [g]
  · intro hd
    simpa using p.three hd
  · intro l hl _hlk hrl hd
    apply Nat.le_of_mul_le_mul_left _ (show 0 < l-3 by omega)
    have t : l-3+3=l := by omega
    have g : 4*(l+1)*(l+2) ≤ (l-3)*(4*l+104) := by
      nlinarith [congrArg (fun n => n*(4*l+104)) t]
    linarith only [Nat.mul_le_mul_right d g,p.plateau l hl (hrl.trans hu) hd]
  · intro l hl hrl hd
    by_cases h4 : 4 ≤ l
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < l-3 by omega)
      have t : l-3+3=l := by omega
      have g : (4*k+6)*(l+2) ≤ (l-3)*(4*k+128) := by
        nlinarith [congrArg (fun n => n*(4*k+128)) t]
      linarith only [Nat.mul_le_mul_right d g,p.large l h4 (hrl.trans hu) hd]
    have cases : (l=2 ∧ k=2) ∨ (l=3 ∧ k=2) ∨ (l=3 ∧ k=3) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := p.two hd
      norm_num at this ⊢
      omega
    all_goals
      have := p.three hd
      norm_num at this ⊢
      omega
  · intro ε hp hl he
    simpa using p.mixed ε hp hl (by simpa using he.trans (Nat.cast_le.mpr hu))

variable {V : Type} {G S : SimpleGraph V}

theorem read_fixed (hk : 2 ≤ k) (g : LongGuarantee G S k r) :
    Covers G S k r (Peel.coefficient k) (FullBlock.rate k r) := by
  refine ⟨g.both.1,?_⟩
  intro x y xy
  obtain ⟨a,b⟩ := g.short.original.2 x y xy
  refine ⟨a,regimes hk le_rfl b,g.short.power x y xy,?_⟩
  intro hl
  simpa only [FullBlock.bound,ite_eq_right (not_le.mpr hl)] using (g.both.2 x y xy).2

theorem read_uniform (hk : 2 ≤ k) (g : Sharp G S k (radius r))
    (j : Hierarchy.Preserves G S (sharpTarget k r)) :
    Covers G S k r (Peel.coefficient k) (Peel.coefficient k) := by
  refine ⟨j.1,?_⟩
  intro x y xy
  obtain ⟨a,b⟩ := g.original.2 x y xy
  have hm : r ≤ radius r := by unfold radius; omega
  refine ⟨a,regimes hk hm b,?_,?_⟩
  · intro hl
    simpa only [sharpTarget,ite_eq_left hl] using (j.2 x y xy).2
  · intro hl
    simpa only [sharpTarget,ite_eq_right (not_le.mpr hl)] using (j.2 x y xy).2

/-- A common short coefficient for all radii. The long coefficient is
    chosen after the radius and before the graph size, graph or pair. -/
theorem fixed (k : ℕ) (hk : 2 ≤ k) :
    h k < 3/4 ∧ ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (4*(k:ℝ))) ∧
      ∀ r : ℕ, 4 ≤ r → ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (4*(k:ℝ))) ∧
        Family k r r 2 a b := by
  refine ⟨h_lt (by omega : 1 ≤ k),Peel.coefficient k,Peel.limit hk,?_⟩
  intro r hr
  refine ⟨FullBlock.rate k r,FullBlock.fixed_limit k r,?_⟩
  intro V inst G hn
  obtain ⟨_,_,S,c,g⟩ := fixed_3_6 G hn hk hr
  obtain ⟨D,v,u⟩ := fixed_3_6_sampled G hn hk hr
  have h2 := size_le hk hr (Fintype.card V)
  refine ⟨⟨S,read_fixed hk g,c.trans ?_⟩,⟨D,fun s => read_fixed hk (v s),u.trans ?_⟩⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*(k:ℝ)+10)]
  · push_cast
    exact add_le_add_right (mul_le_mul_of_nonneg_left h2 (by positivity)) _

/-- One coefficient for both branches, chosen before r. The internal
    parameter used by the sampled schedule is explicitly 2r+6. -/
theorem uniform (k : ℕ) (hk : 2 ≤ k) :
    h k < 3/4 ∧ ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (4*(k:ℝ))) ∧
      ∀ r : ℕ, 4 ≤ r → Family k r (2*r+6) 6 a a := by
  refine ⟨h_lt (by omega : 1 ≤ k),Peel.coefficient k,Peel.limit hk,?_⟩
  intro r hr V inst G hn
  obtain ⟨_,S,c,g,j⟩ := sharp_3_6 G hn hk hr
  obtain ⟨D,v,u⟩ := sharp_3_6_sampled G hn hk hr
  have h2 := size_le hk hr (Fintype.card V)
  refine ⟨⟨S,read_uniform hk g j,c.trans ?_⟩,
    ⟨D,fun s => read_uniform hk (v s).1 (v s).2,u.trans ?_⟩⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*(k:ℝ)+10)]
  · push_cast
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity)) _

/-- Expose the probabilities of the schedule used in Family. -/
theorem schedule_value (n k m i : ℕ) :
    Promote.schedule n k m i = min 1 (quota n m (sizeTerm n k m) (i+1) /
      quota n m (sizeTerm n k m) i) := rfl

theorem quota_start (n m : ℕ) (z : ℝ) : quota n m z 0 = n := by rw [quota]

theorem quota_step (n m i : ℕ) (z : ℝ) :
    quota n m z (i+1) = (quota n m z i)^2 *
      ((if i ≤ 1 then 1 else (m+4)^i : ℕ) : ℝ) / z := by
  rw [quota,factor]

theorem empty_history [Fintype V] (p : ℕ → ℝ) (f : (ℕ → Finset V) → ℝ) :
    Promote.chain p 0 f = f (fun _ => ∅) := by rw [Promote.chain]

theorem conditional [Fintype V] (p : ℕ → ℝ) (i : ℕ) (f : (ℕ → Finset V) → ℝ) :
    Promote.chain p (i+1) f =
      Promote.chain p i (fun s : ℕ → Finset V =>
        let A := if i=0 then Finset.univ else s i
        ∑ B ∈ A.powerset, ((p i)^B.card * (1-p i)^(A.card-B.card)) *
          f (Function.update s (i+1) B)) := by
  rw [Promote.chain]
  rfl

end Review36
end
