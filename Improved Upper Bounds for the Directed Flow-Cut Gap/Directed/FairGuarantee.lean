import Directed.FairOutput
noncomputable section
namespace Directed.Fair
open Finset Adaptive
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  (G : V → V → Prop) [DecidableRel G] {L ρ : ℝ} {m D : ℕ}

def bad (m D : ℕ) (L ρ : ℝ) (us : List (Finset V)) :=
    ∀ u ∈ us, ((Fintype.card V:ℝ)/L)^3 * (Adaptive.overhead m D ρ)^2 < ((univ \ u).card:ℝ)^2

def height (n D C : ℕ) := (D*C)*(n^2 * budget n)

def Exact {X : Type} (p : Law X) (c : Code X) :=
  (∀ f, c.val f = p.mean f) ∧
  ∀ (A : X → Prop) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ b ≥ N,
    c.seen b (fun x => if A x then 1 else 0) ≤ p.prob A ∧
    p.prob A < c.seen b (fun x => if A x then 1 else 0) + ε

def Work {X : Type} (c : Code X) (d : ℕ) :=
  (∀ b, Code.fair b (fun t => (Code.spent t c:ℝ)) ≤ 2*(d:ℝ)) ∧
  (∀ b : ℕ, (b:ℝ)*c.tail b ≤ 2*(d:ℝ)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ b ≥ N, c.tail b < ε

theorem fair_bits (hl : 1 ≤ L) (hlN : L ≤ Fintype.card V) (hq : RatVal L)
    (hD : Fintype.card V ≤ 2^D) (hp : 0 < ρ)
    (hρ : (Fintype.card V:ℝ)^3 < ρ^m) (C : ℕ) :
    ∃ (p : Law (Finset V)) (c : Code (List (Finset V))),
      Original G L ρ p ∧ Printed G ρ (P0 G L) univ (w0 L) (1/L) p ∧ c.ok ∧
      Exact (p.runs (D*C)) c ∧ Work c (height (Fintype.card V) D C) ∧
      (∀ t us, Code.read t c = .emit us →
        us.length = D*C ∧ ∀ u ∈ us, Program.Transversal G L (univ \ u)) ∧
      c.val (fun us => if bad m D L ρ us then 1 else 0) ≤ 1/(Fintype.card V:ℝ)^C := by
  have hl' := zero_lt_one.trans_le hl
  have qr := rat_one.div hq
  obtain ⟨p,r,pr,h⟩ := realize ρ (Adaptive.start (G:=G) hl') (by positivity)
    (fun _ _ _ => qr) qr
  have bound : Implements p (Fintype.card V^2*budget (Fintype.card V)) :=
    h.weaken (Nat.mul_le_mul_right _ (card_bound _))
  obtain ⟨all,fail⟩ := algorithm_two hl hlN hD hp hρ r C
  obtain ⟨c,hc,hd,he,valid⟩ := output (bound.repeat (D*C))
    (fun us => us.length = D*C ∧ ∀ u ∈ us, Program.Transversal G L (univ \ u))
    (runs_valid (p:=p) _ all (D*C))
  refine ⟨p,c,r,pr,hc,⟨he,?_⟩,⟨?_,?_,?_⟩,valid,?_⟩
  · intro A ε pos
    have hA (x : List (Finset V)) : 0 ≤ (if A x then (1:ℝ) else 0) ∧
        (if A x then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    simpa only [he,Law.prob] using Code.limit hc hA pos
  · exact fun b => (Code.expectation b c).trans (by unfold height; gcongr)
  · exact fun b => (Code.tail_bound b c).trans (by unfold height; gcongr)
  · exact fun _ e => Code.almost_sure c e
  · rw [he]
    exact fail
end Directed.Fair
