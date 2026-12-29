import DynamicSpanners.Hitting
import DynamicSpanners.Partial

namespace DynamicSpanners.Bernoulli
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

def factor (a : ℝ) (n : ℕ) := a * log (4*(n:ℝ)^5) + 1

def Correct (g : ℕ → Graph V) (d : ℕ) (x : ℝ) (S : Finset V) :=
  (S.card : ℝ) ≤ 3*x*Fintype.card V/d ∧
  ∀ t < 4*(Fintype.card V)^3, ∀ m : Mode,
    Partial m.k d (m.cost (Fintype.card V) S.card) (g t) (m.emit (g t) S) (B d (g t)) ∧
    Spanner m.k (g t) (bottom m d S (g t)) ∧
    (bottom m d S (g t)).card ≤ m.cost (Fintype.card V) S.card + Fintype.card V*d

/-- One fixed sample works for all snapshots in a prescribed window, simultaneously
for both stretch factors. Shorter windows can be padded with empty graphs. -/
theorem snapshots (g : ℕ → Graph V) {d : ℕ} (hd : 1 ≤ d) (dn : d ≤ Fintype.card V)
    {a : ℝ} (ha : 1 ≤ a) :
    let x := factor a (Fintype.card V)
    prob (rate x d) univ (fun S => ¬ Correct g d x S) ≤ 1/(Fintype.card V:ℝ)^a := by
  intro x
  let n := Fintype.card V
  let T := 4*n^3
  let idx := range T ×ˢ (univ : Finset V)
  let U := fun i : ℕ × V =>
    if d < (nbr (g i.1) i.2).card then nbr (g i.1) i.2 else univ
  have hn : 1 ≤ n := hd.trans dn
  have ic : idx.card = T*n := by simp [idx,n]
  have many : idx.Nonempty := card_pos.mp (by rw [ic]; unfold T; positivity)
  have ok (i) (_ : i ∈ idx) : U i ⊆ (univ : Finset V) ∧ (d:ℝ) ≤ (U i).card := by
    refine ⟨subset_univ _,?_⟩
    have e : d ≤ (U i).card := by
      unfold U
      split
      · omega
      · simpa using dn
    exact_mod_cast e
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  have h := lemma23 univ U idx many pos ha ok
  have eq : (idx.card : ℝ) * (Fintype.card V : ℝ) = 4*(Fintype.card V:ℝ)^5 := by
    rw [ic]
    unfold T n
    push_cast
    ring
  rw [card_univ,eq] at h
  have x0 : 0 ≤ x := by
    have nn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have w := log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4)
      (one_le_pow₀ nn (n := 5)))
    exact add_nonneg (mul_nonneg (by linarith) w) zero_le_one
  apply le_trans _ h
  apply prob_mono (le_min (div_nonneg x0 pos.le) zero_le_one) (min_le_right _ _)
  intro S fail
  by_contra good
  apply fail
  refine ⟨?_,?_⟩
  · have v : (S.card:ℝ) ≤ 3*x*(univ : Finset V).card/d :=
      le_of_not_gt (fun z => good (.inr z))
    rwa [card_univ] at v
  · intro t ht m
    have hits : Hits (g t) S d := by
      intro u big
      by_contra no
      apply good
      left
      refine ⟨(t,u),mem_product.mpr ⟨mem_range.mpr ht,mem_univ _⟩,?_⟩
      simp only [U, big]
      exact disjoint_left.mpr fun v h1 h2 => no ⟨v,mem_inter.mpr ⟨h1,h2⟩⟩
    obtain ⟨s,c,z⟩ := bottom_spec m d S (g t) hits
    exact ⟨partialAt m _ _ _ hits,adjacency s c,z⟩
end
end DynamicSpanners.Bernoulli
