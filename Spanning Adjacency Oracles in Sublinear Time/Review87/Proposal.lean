import Review87.Scales
import Spanning.RegularTrade

/-! Proposed parameter in the prose AFTER Corollary 4.2 only.
No change to either numbered result. The candidate uses the original
rounded algorithm at the real parameter √n/W, independent of A. -/
namespace Spanning.Review87.Proposal
open Finset Real Scales Regular Price

noncomputable def rate (C : ℝ) (n : ℕ) := choiceR (workFactor ⌈C⌉₊ n) n

def sizeFactor (c n : ℕ) := edgeFactor .three c n * workFactor c n

def Faster (D : ℕ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ N, ∀ n : ℕ, N ≤ n → a * √(n:ℝ) ≤ D n

variable {n : ℕ} {D C A : ℝ}

def Within (I : Input n) (C A : ℝ) (q : Memory.CPU.Task (Regular.Query n)) :=
  (q.steps:ℝ) ≤ n*√(n:ℝ) ∧ A*q.steps ≤ I.graph.card ∧
  ∃ H, Decodes .three I q.val H ∧ Spanner I.graph H 3 ∧
    (H.card:ℝ) ≤ sizeFactor ⌈C⌉₊ n * ((n:ℝ)*√(n:ℝ))

theorem positive (c n : ℕ) : 1 ≤ workFactor c n := by
  unfold workFactor
  omega

theorem transfer {I : Input n} (hn : 1 < n) (h : Parameters I.graph D C (rate C n))
    (a : 0 < A) (large : 2*C*A*√(n:ℝ) ≤ D)
    (q : Memory.CPU.Task (Regular.Query n))
    (good : Limits .three I (rate C n)
      ((edgeFactor .three ⌈C⌉₊ n:ℝ)*baseSize .three n D (rate C n))
      (workFactor ⌈C⌉₊ n) q) : Within I C A q := by
  obtain ⟨cost,H,dec,sp,sz⟩ := good
  obtain ⟨time,size⟩ := rescale (positive ⌈C⌉₊ n) (Nat.zero_lt_of_lt hn)
  have t := cost.trans time.le
  refine ⟨t,relative I h.lower h.cp a large t,H,dec,sp,sz.trans ?_⟩
  rw [baseSize,rate,size,sizeFactor,Nat.cast_mul,mul_assoc]

open Classical in
def Attained (I : Input n) (D C A : ℝ) :=
  ∃ h : Parameters I.graph D C (rate C n),
    (∃ b : ℕ, Fintype.card (Seed n C (rate C n)) = 2^b ∧
      (b:ℝ) ≤ n*√(n:ℝ) ∧ A*b ≤ I.graph.card) ∧
    n^21*(univ.filter fun x : Seed n C (rate C n) =>
      ¬Within I C A (runReal .three h x)).card ≤ Fintype.card (Seed n C (rate C n))

theorem instance_bound (I : Input n) (hn : 1 < n)
    (fit : workFactor ⌈C⌉₊ n ^ 2 ≤ n) (band : Band I.graph D C)
    (a : 0 < A) (wide : √(n:ℝ) ≤ D) (large : 2*C*A*√(n:ℝ) ≤ D) :
    Attained I D C A := by
  classical
  obtain ⟨rp,up⟩ := rangeR (positive _ _) fit band.cp wide
  have h : Parameters I.graph D C (rate C n) := applicable band rp up
  obtain ⟨b,e,t⟩ := seed_limit hn C h.rp
  have bound := t.trans (rescale (positive ⌈C⌉₊ n) (Nat.zero_lt_of_lt hn)).1.le
  refine ⟨h,⟨b,e,bound,relative I band.lower band.cp a large bound⟩,?_⟩
  apply le_trans _ (trade_regular .three hn h)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨u,fail⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,fun g => fail (transfer hn h a large _ g)⟩

/-- For every fixed factor A>0, eventually both costs are ≤m/A.
The sampler and its parameter do not depend on A. -/
theorem candidate (C : ℝ) (cp : 1 ≤ C) (D : ℕ → ℝ) (density : Faster D) :
    Poly (sizeFactor ⌈C⌉₊) ∧
    ∀ A : ℝ, 0 < A → ∃ N : ℕ, ∀ n ≥ N, ∀ I : Input n,
      Band I.graph (D n) C → Attained I (D n) C A := by
  obtain ⟨w,f,_⟩ := rates_poly .three ⌈C⌉₊
  refine ⟨f.mul w,?_⟩
  intro A a
  obtain ⟨N,fit⟩ := (w.power 2).eventual
  obtain ⟨M,wide⟩ := density 1 zero_lt_one
  obtain ⟨L,large⟩ := density (2*C*A) (mul_pos (by linarith) a)
  refine ⟨N+M+L,?_⟩
  intro n hn I band
  obtain ⟨two,small⟩ := fit n (by omega)
  exact instance_bound I two small band a (by simpa using wide n (by omega))
    (large n (by omega))

end Spanning.Review87.Proposal
