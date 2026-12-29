import PublicGoods
set_option autoImplicit false
noncomputable section
open PublicGoods Set
namespace Crosscheck
open Grid

/-- Direct coordinate statement with arbitrary real deviations. -/
theorem levels {n : ℕ} (E : Economy (Fin n)) (a : Vec (Fin n)) (ε : ℝ) (hp : 0 < ε)
    (q : Probe (Fin n)) (ref : Vec (Fin n)) (r : (Fin n → ℕ) → Vec (Fin n))
    (h0 : ∀ i, |ref i - E.u a i| ≤ ε/8)
    (h1 : ∀ d, (∀ i, d i ≤ ⌈2/ε⌉₊) → ∀ i,
      |r d i - E.u (fun j => (d j : ℝ) / (⌈2/ε⌉₊ : ℝ)) i| ≤ ε/8)
    (hq : ∀ d i, q d i = true ↔ ref i + ε/4 < r d i) :
    let k := ⌈2/ε⌉₊
    let out := decideGap q k
    out.1 ≤ n*k + 1 ∧
    (out.2 = none →
      ∀ (C : Set (Fin n)) (b : Vec (Fin n)), C.Nonempty →
      (∀ i, 0 ≤ b i ∧ b i ≤ 1) → (∀ i, i ∉ C → b i = 0) →
      ∃ i ∈ C, E.u b i ≤ E.u a i + ε) ∧
    (∀ d, out.2 = some d →
      ∃ (C : Set (Fin n)) (b : Vec (Fin n)), C.Nonempty ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧ (∀ i, i ∉ C → b i = 0) ∧
      (∀ i ∈ C, E.u a i < E.u b i) ∧ (∀ i, b i = (d i : ℝ) / (k:ℝ))) := by
  dsimp only
  obtain ⟨h,s⟩ := noisy_values E a hp ref r h0 h1 hq
  refine ⟨by simpa using h,?_,?_⟩
  · intro he C b hc hb hs
    rw [he] at s
    by_contra! hh
    exact s ⟨C,b,hc,⟨fun i => (hb i).1,fun i => (hb i).2⟩,hs,hh⟩
  intro d he
  rw [he] at s
  unfold Sound at s
  exact ⟨_,_,s.1,fun i => ⟨s.2.1.1 i,s.2.1.2 i⟩,s.2.2.1,s.2.2.2,fun _ => rfl⟩

open SecondRound
local instance : Nonempty S := ⟨firstAgent⟩
/-- One admissible sequence of choices for the sign-normalized tests. -/
theorem prefix_fails :
    Inside a ∧ game.Pareto a ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      equal s ∈ feasible s ∧ objective (equal s) = 0 ∧ IsMaxOn objective (feasible s) (equal s)) ∧
    game.Opt a (game.u a) a ∧
    (∀ i, equal (-1) i < 0) ∧
    (∀ i, a 2 / equal (-1) 2 ≤ a i / equal (-1) i) ∧
    (∀ i, a 2 / -equal (-1) 2 ≤ a i / -equal (-1) i) ∧
    (Finset.univ : Finset A).erase 2 = S ∧
    pair.Opt (PublicGoods.restrict S a) (PublicGoods.restrict S (game.u a)) cap ∧
    (∀ y, pair.Opt cap target y → y = cap) ∧
    pair.u cap ≤ target ∧ better ∈ Box ∧
    (∀ i, pair.u cap i < pair.u better i) ∧
    pair.u cap firstAgent - target firstAgent < pair.u cap nextAgent - target nextAgent := by
  obtain ⟨hn,h1,h2,hs⟩ := both_hit_rules
  obtain ⟨ho,hu,ht,_,_,hg⟩ := lemma18_failure
  exact ⟨inside,pareto,fun s _ =>
    ⟨(optimizer s).1,(optimizer s).2.1,(optimizer s).2.2.1⟩,
    first,hn,h1,h2,hs,ho,hu,ht,strict_improvement.1,strict_improvement.2,hg⟩
end Crosscheck
