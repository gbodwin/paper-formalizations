import Directed.TieBound
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

def one (L : ℚ) :=
  let P := initial G L
  play G s past (logarithmic (Fintype.card V)) P.card [] P univ (fun _ _ => 1/L) (1/L)

theorem one_spec (h : Legal G s) (hn : 0 < Fintype.card V) (hl : 0 < L) :
    let n := Fintype.card V
    ∃ p, Original G (L:ℝ) (logTwo n) p ∧
      Printed G (logTwo n) (P0 G (L:ℝ)) univ (w0 (L:ℝ)) (1/(L:ℝ)) p ∧
      Matches (one G s past L) p (n^2 * Fair.budget n) := by
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 (L:ℝ) := by
    funext j x; simp [real,lift,w0]
  have e : (((1:ℚ)/L:ℚ):ℝ) = 1/(L:ℝ) := by simp
  have v : OK G (initial G L) univ (real (fun _ _ => (1:ℚ)/L)) (((1:ℚ)/L:ℚ):ℝ) := by
    rw [he,e,initial_eq G hl]
    exact Adaptive.start (by positivity)
  obtain ⟨p,r,f,c⟩ := play_spec G s past [] h (logarithmic_spec hn) v (by positivity) rfl
  rw [he,e,initial_eq G hl] at r f
  exact ⟨p,r,f,⟨c.ok,c.depth.trans (Nat.mul_le_mul_right _ (card_bound _)),c.same⟩⟩

def batch (L : ℚ) : ℕ → List (Finset V) → Code (List (Finset V))
  | 0,_ => .emit []
  | k+1,a => (one G s a L).bind fun x =>
    (batch L k (x::a)).bind (fun xs => .emit (x::xs))

theorem batch_spec (h : Legal G s) (hn : 0 < Fintype.card V) (hl : 0 < L) (k : ℕ) :
    let n := Fintype.card V
    ∃ q, Schedule G L (logTwo n) k q ∧
      Matches (batch G s L k past) q (k*(n^2 * Fair.budget n)) := by
  intro n
  induction k generalizing past with
  | zero =>
    refine ⟨_,.done,⟨trivial,Nat.zero_le _,fun f => ?_⟩⟩
    rw [Law.pure_mean]; rfl
  | succ k ih =>
    obtain ⟨p,run,_,e⟩ := one_spec G s past h hn hl
    choose q sch m using fun x => ih (x::past)
    refine ⟨_,.step (q:=fun i => q (p.out i)) run (fun i => sch _),?_⟩
    rw [batch]
    constructor
    · exact Code.bind_ok _ _ e.ok fun x => ((m x).map (List.cons x)).ok
    · apply (Code.bind_depth _ _ (d:=k*(n^2*Fair.budget n))
        (fun x => ((m x).map (List.cons x)).depth)).trans
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add_left e.depth _
    · intro f
      rw [Code.bind_val,e.same,consLaw,Law.chain,Law.mean]
      apply sum_congr rfl
      intro i _
      rw [Code.bind_val,(m _).same,Law.chain]
      simp only [Law.pure_mean,Code.val]
      rfl

def code (L : ℚ) (C : ℕ) := (batch G s L (rounds (Fintype.card V)*C) []).bind
  fun us => .emit (answer us)
end Directed.Ties
