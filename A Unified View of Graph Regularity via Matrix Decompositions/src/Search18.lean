import Separator18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Learn
open Oracle
variable {V : Type} [Fintype V]

def trials (n r : ℕ) := n * (36*r+1)^2 + 1

variable (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) (r : ℕ)

def scaled (z : V → ℝ) (i : V) := reward A τ find r z i / (r * τ^2 / 36)
def trial (t : ℕ) := play (run (scaled A τ find r) t)
def good :=
  (range (trials (Fintype.card V) r)).filter (fun t => pass A τ find r (trial A τ find r t))
def pickTrial := if h : (good A τ find r).Nonempty then (good A τ find r).min' h else 0
def learned := diag A (trial A τ find r (pickTrial A τ find r))

theorem scaled_ev (p z : V → ℝ) :
    ev p (scaled A τ find r z) = ev p (reward A τ find r z) / (r * τ^2 / 36) := by
  simp only [ev,scaled,← mul_div_assoc,← sum_div]

theorem search [Nonempty V] (ha : ∀ p, 0 ≤ A p) (ht : 0 < total A) (hτ : 0 < τ)
    (hr : 0 < r) {d : V → ℝ} {s : ℕ} {B L : ℝ} (hs : 0 < s) (hp : Pseudo A d s B)
    (enough : B ≤ Real.sqrt s * (τ/2)) (hl : 0 < L) (budget : total A / L ≤ τ/2)
    (room : 18 * L * B^2 ≤ r * τ^2) :
    pickTrial A τ find r < trials (Fintype.card V) r ∧
    pass A τ find r (trial A τ find r (pickTrial A τ find r)) := by
  have hu := mu_prob ha ht
  obtain ⟨Y,near,bound⟩ := witness ha ht hs hp enough hl budget
  have hd := norm_prob (fun i => (hp.1 i).le) (positive_mass hp.1)
  have t : Fintype.card V * (36*(r:ℝ)+1)^2 < trials (Fintype.card V) r * (1:ℝ)^2 := by
    unfold trials
    push_cast
    linarith
  have pos : 0 < r * τ^2 / 36 := by positivity
  have spec (z : V → ℝ) (hz : Prob z) (bad : ¬pass A τ find r z) :
      (∀ i, 0 ≤ scaled A τ find r z i ∧ scaled A τ find r z i ≤ 36*(r:ℝ)+1-1) ∧
      (1:ℝ)+1 ≤ ev (normed d) (scaled A τ find r z) - ev z (scaled A τ find r z) := by
    constructor
    · intro i
      have h := small A τ find r hu hτ hz i
      exact ⟨div_nonneg h.1 pos.le,(div_le_iff₀ pos).mpr (by linarith only [h.2])⟩
    · rw [scaled_ev,scaled_ev,← sub_div]
      exact (le_div_iff₀ pos).mpr (by
        linarith only [separation A τ find r hu hτ hz near bound room bad])
  obtain ⟨i,hi,hi'⟩ := succeeds _ _ hd zero_lt_one spec _ t
  have h : (good A τ find r).Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩
  have m := mem_filter.mp ((good A τ find r).min'_mem h)
  rw [pickTrial,dite_eq_left h]
  exact ⟨mem_range.mp m.1,m.2⟩

theorem learned_prop [Nonempty V] (ha : ∀ p, 0 ≤ A p) (ht : 0 < total A) (hτ : 0 < τ)
    (hr : 0 < r) {d : V → ℝ} {s : ℕ} {B L K : ℝ} (hs : 0 < s) (hp : Pseudo A d s B)
    (enough : B ≤ Real.sqrt s * (τ/2)) (hl : 0 < L) (budget : total A / L ≤ τ/2)
    (room : 18 * L * B^2 ≤ r * τ^2) (hk : 0 ≤ K) (oracle : Guarantee find K) :
    let D := learned A τ find r
    (∀ i, 0 < D i) ∧ mass D = 3 ∧
    ∀ C, |rect (A - full D (decode D (walk A D τ find r))) C| ≤ K * (2 * τ) := by
  intro D
  have st := search A τ find r ha ht hτ hr hs hp enough hl budget room
  have p : (∀ i, 0 < D i) ∧ mass D = 3 :=
    diag_prop (mu_prob ha ht) (play_prob (run_nn _ _))
  refine ⟨p.1,p.2,fun C => ?_⟩
  rw [← restore p.1]
  exact (oracle _ C).trans (mul_le_mul_of_nonneg_left st.2 hk)

end GraphRegularity.Learn
