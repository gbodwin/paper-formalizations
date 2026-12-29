import ShortcutComm.Law

/-! Randomized public-coin disjointness with arbitrary per-input error
below one half, as needed in Definition 5 and Theorem 25. Only Bob
must answer. The extra public decision bit is accounted for explicitly. -/

namespace ShortcutComm
noncomputable section
open Finset

namespace Info
variable {I S : Type} [Fintype S] {μ : Law S} {p : S → Decision I} {ρ : ℝ} {q : ℕ}

def answer (p : Decision I) (x y : Cube I) := (p.out x y) y

theorem separation (hs : Decides μ p ρ) {a b x y : Cube I}
    (ha : Disj a b) (hx : ¬Disj x y) :
    1 - 2*ρ ≤ μ.avg (fun s => bit (answer (p s) a b) - bit (answer (p s) x y)) := by
  have hy := le_trans (hs a b)
    (μ.yes (f := fun s => answer (p s) a b) (fun _ he => he.mpr ha))
  have hn := le_trans (hs x y)
    (μ.no (f := fun s => answer (p s) x y) (fun _ he ht => hx (he.mp ht)))
  rw [μ.sub]
  linarith

theorem positive [Nonempty I] (hr : ρ < 1/2) (hs : Decides μ p ρ)
    (hc : ∀ s x y, (p s).cost x y ≤ q) : 1 ≤ q := by
  by_contra! h
  let a : Cube I := fun _ => false
  let b : Cube I := fun _ => true
  have hn : ¬Disj b b := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro he
    simpa [b] using he i
  have he := separation hs (a := a) (b := b) (fun _ => .inl rfl) hn
  have hz (s : S) : answer (p s) a b = answer (p s) b b := by
    unfold answer
    rw [zero_cost (p s) a b b (by have := hc s a b; omega)]
  simp only [hz,sub_self,μ.const] at he
  linarith

variable [DecidableEq I]

theorem disj_zero (z w : Cube I) (i : I) : Disj (X z w i false) (Y z w i false) := by
  intro j
  cases hz : z j <;> by_cases h : j = i <;> simp [X,Y,left,right,hz,h]

theorem not_disj_one (z w : Cube I) (i : I) : ¬Disj (X z w i true) (Y z w i true) := by
  intro h
  simpa [X,Y] using h i

def trial (q : ℕ) (p : Decision I) (z : Cube I) (i : I) (w : Cube I) :=
  gap (label q p) (fun t => t 0) z i w

theorem trial_lower (hs : Decides μ p ρ) (q : ℕ) (z : Cube I) (i : I) (w : Cube I) :
    1 - 2*ρ ≤ μ.avg (fun s => trial q (p s) z i w) := by
  simpa only [trial,gap,plant,label,Fin.cons_zero,answer] using
    separation hs (disj_zero z w i) (not_disj_one z w i)

variable [Fintype I]

theorem total_lower (hs : Decides μ p ρ) (q : ℕ) :
    volume I * (Fintype.card I * (volume I * (1 - 2*ρ))) ≤
      μ.avg (fun s => ∑ z, ∑ i, ∑ w, trial q (p s) z i w) := by
  have ht := sum_le_sum (s := univ) fun z _ =>
    sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun w _ => trial_lower hs q z i w
  simp only [sum_const,card_univ,nsmul_eq_mul] at ht
  simp only [Law.swap]
  exact ht

theorem information (hs : Decides μ p ρ) (hc : ∀ s x y, (p s).cost x y ≤ q)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) :
    θ * Fintype.card I * (1-2*ρ) ≤ 4 * ((q:ℝ)+1+Fintype.card I*(2*θ^2)) := by
  have hu : μ.avg (fun s => θ * (∑ z, ∑ i, ∑ w, trial q (p s) z i w)) ≤
      4 * (volume I)^2 * (↑(q+1:ℕ) + Fintype.card I * (2*θ^2)) :=
    μ.upper (fun s => deterministic (label_rect (p s) (hc s)) (fun t => t 0) h0 h1)
  rw [μ.scale,Nat.cast_add,Nat.cast_one] at hu
  have h := le_trans (mul_le_mul_of_nonneg_left (total_lower hs q) h0) hu
  apply le_of_mul_le_mul_left _ (pow_pos (volume_pos I) 2)
  linarith

end Info

def disjRate (ρ : ℝ) := (1-2*ρ)^2 / 256

theorem disjRate_pos {ρ : ℝ} (hr : ρ < 1/2) : 0 < disjRate ρ :=
  div_pos (pow_pos (by linarith) _) (by norm_num)

/-- Definition 5. Every protocol of worst-case cost q bits that decides
DISJ on an arbitrary finite coordinate set has q ≥ (1−2ρ)² m / 256. -/
theorem disjLower {I S : Type} [Fintype I] [Fintype S] {μ : Law S}
    {p : S → Decision I} {ρ : ℝ} {q : ℕ} (h0 : 0 ≤ ρ) (hr : ρ < 1/2)
    (hs : Decides μ p ρ) (hc : ∀ s x y, (p s).cost x y ≤ q) :
    disjRate ρ * Fintype.card I ≤ q := by
  classical
  rcases isEmpty_or_nonempty I with hi | hi
  · simp
  · have hq : (1:ℝ) ≤ q := by exact_mod_cast Info.positive hr hs hc
    have h := Info.information hs hc (θ := (1-2*ρ)/16) (by linarith) (by linarith)
    unfold disjRate
    linarith

end
end ShortcutComm
