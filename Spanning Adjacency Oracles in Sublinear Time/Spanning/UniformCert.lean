import Spanning.UniformMain
import Spanning.KGuardFamily

namespace Spanning.CertRead.Uniform
open Scales Total.Uniform Memory Memory.Bounds Sampling Sampling.Machine State Finset
variable {n : ℕ} {f : ℕ → ℕ}

structure Data (n : ℕ) extends Instance n where
  two : 2 ≤ n

noncomputable def budget (f : ℕ → ℕ) (a : Data n) :=
  let L := Nat.clog 2 n
  f n*cap n L (counter a.toInstance) (L*99) (f n)+4

abbrev Coins (f : ℕ → ℕ) (a : Data n) :=
  BlockTape (Nat.clog 2 n) (budget f a/coinCost (Nat.clog 2 n))

def Achieved (f : ℕ → ℕ) (a : Data n) (z : Coins f a) : Prop :=
  let q := prepare a.input a.two (counter a.toInstance) (f n) z
  reliable a.input (f n) q.val ∧ q.steps ≤ budget f a+2 ∧
    ((robust a.input q.val).card:ℝ) ≤ f n*((1+a.ε)*n)

theorem high_certificate (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    High (A := Data) (fun _ a => chance (Achieved f a)) := by
  classical
  obtain ⟨_,_,N,g⟩ := robust_family h positive
  refine ⟨81,max 2 N,by decide,le_max_left _ _,fun n hn a => ?_⟩
  obtain ⟨two,w⟩ := g n (max_le_iff.mp hn).2
  obtain ⟨count,_,_,u⟩ := w a.ε a.pos a.small
  have pos : 0 < Fintype.card (Coins f a) := by
    unfold Coins budget counter
    rw [count]
    positivity
  have b := (u a.input).2
  rw [mul_comm,← count] at b
  refine high_chance _ _ ?_ (by omega : 1 ≤ n) pos b
  intro z hz
  obtain ⟨cost,correct⟩ := (u a.input).1 z
  exact lt_of_not_ge (fun r => hz ⟨correct,cost,r⟩)

theorem soft_certificate (h : Poly f) (positive : ∀ n, 1 ≤ f n) :
    Soft (A := fun n => Σ a : Data n, Coins f a)
      (fun n x => ((prepare x.1.input x.1.two (counter x.1.toInstance) (f n) x.2).steps:ℝ))
      (fun n x => (n:ℝ)/x.1.ε) := by
  obtain ⟨p,_,N,g⟩ := robust_family h positive
  obtain ⟨C,d,M,r⟩ := p.add (constant 2)
  refine ⟨C,d,max N M,fun n hn x => ?_⟩
  obtain ⟨a,z⟩ := x
  obtain ⟨_,w⟩ := g n (max_le_iff.mp hn).1
  obtain ⟨_,_,lim,u⟩ := w a.ε a.pos a.small
  have e := a.pos
  have one : 1 ≤ (n:ℝ)/a.ε := by
    rw [le_div_iff₀ e,one_mul]
    exact a.small.le.trans (by exact_mod_cast (show 1 ≤ n from le_trans (by decide) a.two))
  have t := Nat.cast_le (α := ℝ) |>.mpr ((u a.input).1 z).1
  refine ⟨by positivity,t.trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((multiplier f n:ℝ)+2) ≤ (C:ℝ)*((Nat.clog 2 n:ℝ)+1)^d by
      exact_mod_cast r n (max_le_iff.mp hn).2) (zero_le_one.trans one))
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul,← mul_div_assoc,mul_comm (multiplier f n:ℝ)]
  exact add_le_add lim (by linarith)

end Spanning.CertRead.Uniform
