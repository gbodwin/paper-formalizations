import Unlayered.RealBounds
namespace Unlayered.RealBounds
open Finset SimpleGraph
noncomputable section
variable {n : ℕ} {G H : Graph n} {P : Finset (Fin n × Fin n)} {b k : ℝ}

def Meets (G H : Graph n) (P : Finset (Fin n × Fin n)) (k : ℝ) :=
  H ≤ G ∧ ∀ p ∈ P, G.Reachable p.1 p.2 → H.Reachable p.1 p.2 ∧
    (H.dist p.1 p.2 : ℝ) ≤ G.dist p.1 p.2 + k

theorem floor_error (h : Meets G H P k) : PairwiseAdditive G H P ⌊k⌋₊ := by
  refine ⟨h.1,?_⟩
  intro p hp
  by_cases hr : G.Reachable p.1 p.2
  · obtain ⟨ht,hk⟩ := h.2 p hp hr
    rw [← hr.coe_dist_eq_edist,← ht.coe_dist_eq_edist,← ENat.natCast_add,
      ENat.natCast_le_natCast]
    have hh := Nat.lt_floor_add_one k
    by_contra! hgt
    have hu : (G.dist p.1 p.2 : ℝ) + ⌊k⌋₊ + 1 ≤ H.dist p.1 p.2 := by exact_mod_cast hgt
    linarith
  · rw [edist_eq_top_of_not_reachable hr,top_add];exact le_top

def SubRoot (k : ℕ → ℝ) :=
  (∀ n, 0 ≤ k n) ∧ ∀ B : ℝ, 0 < B → ∃ N : ℕ, ∀ n ≥ N, (B*k n)^7 < n

theorem sub_root {k : ℕ → ℝ} (hk : SubRoot k) : SubSeventh (fun n => ⌊k n⌋₊) := by
  intro B
  obtain ⟨N,hN⟩ := hk.2 (B+1) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  have hh : ((B : ℝ)*⌊k n⌋₊)^7 < n := (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (by linarith : (B : ℝ) ≤ B+1) (Nat.floor_le (hk.1 n))
      (by positivity) (by positivity)) 7).trans_lt (hN n hn)
  exact_mod_cast hh

theorem theorem2 (k : ℕ → ℝ) (hk : SubRoot k) (b : ℝ) (N : ℕ) :
    ∃ n ≥ N, ∃ G : Graph n, ∀ H, Budget H b → ¬ Meets G H univ (k n) := by
  obtain ⟨n,hn,G,h⟩ := Round.Pruned.theorem2 _ (sub_root hk) ⌈b⌉₊ N
  exact ⟨n,hn,G,fun H hs ha => h H (round_budget hs) (allPairs.mpr (floor_error ha))⟩

theorem theorem4 (k : ℝ) (p : ℕ → ℕ) (hp : SuperRoot p) (hc : ∀ n, p n ≤ n*n)
    (b : ℝ) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : Graph n) (P : Finset (Fin n × Fin n)), P.card = p n ∧
      ∀ H, Budget H b → ¬ Meets G H P k := by
  obtain ⟨n,hn,G,P,hP,h⟩ := Round.Pruned.theorem4 ⌊k⌋₊ p hp hc ⌈b⌉₊ N
  exact ⟨n,hn,G,P,hP,fun H hs ha => h H (round_budget hs) (floor_error ha)⟩
end
end Unlayered.RealBounds
