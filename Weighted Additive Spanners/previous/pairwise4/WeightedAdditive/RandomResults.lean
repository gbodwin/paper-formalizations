import WeightedAdditive.RandomPairs
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V]
local notation "n" => Fintype.card V

theorem bernoulli7 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (2*G.W) ∧ #H^3 ≤ (3*(67228*(3*n))*2^1)^3 * #P^1 := by
  by_cases hn : 0 < n
  · apply pairsPower (by decide) (by decide) (by decide)
    intro q hq S hs
    obtain ⟨O,trial⟩ := random7 G hn hq hs
    rw [show 67228*(3*n)*q^1 = 67228*(3*n*q) by ring]
    exact trial.toRound (by positivity)
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem bernoulli8 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (4*G.W) ∧ #H^7 ≤ (3*(67228*(6*n))*2^2)^7 * #P^2 := by
  by_cases hn : 0 < n
  · apply pairsPower (by decide) (by decide) (by decide)
    intro q hq S hs
    obtain ⟨O,trial⟩ := random8 G hn hq hs
    rw [show 67228*(6*n)*q^2 = 67228*(6*n*q^2) by ring]
    exact trial.toRound (by positivity)
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem bernoulli9 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (8*G.W) ∧ #H^4 ≤ (3*(67228*(17*n))*2^1)^4 * #P^1 := by
  by_cases hn : 0 < n
  · apply pairsPower (by decide) (by decide) (by decide)
    intro q hq S hs
    obtain ⟨O,trial⟩ := random9 G hn hq hs
    rw [show 67228*(17*n)*q^1 = 67228*(17*n*q) by ring]
    exact trial.toRound (by positivity)
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩


theorem bernoulli11 (G : Graph V) :
    ∃ H, Spans G H univ (4*G.W) ∧
      #H^5 ≤ ((4*67228*6)*(Nat.log 2 (n*n)+1))^5 * n^7 := by
  by_cases hn : 0 < n
  · obtain ⟨q,lo,hi⟩ := ceilRoot («n» := n) (k := 5) (by decide)
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at lo; omega)
    let t := Nat.log 2 (n*n)+1
    have step : ∀ P, Round G P (67228*(6*n*q^2)) (4*G.W) := by
      intro P
      obtain ⟨O,trial⟩ := random11 G hn hq lo P
      exact trial.toRound (by positivity)
    obtain ⟨H,sp,sz⟩ := repeatRound step t univ
      (by simpa [t] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n*n))
    refine ⟨H,sp,(Nat.pow_le_pow_left sz 5).trans ?_⟩
    rw [mul_pow,mul_pow 67228,mul_pow (6*n),show (q^2)^5 = (q^5)^2 by ring]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)))).trans
    dsimp [t]
    apply le_of_eq
    ring
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

/-- Actual independent draws on all pairs. Failure ≤ n²/2^k and size bounded on every draw. -/
theorem amplified11 (G : Graph V) (hn : 0 < n) {q : ℕ} (hq : 0 < q) (h : n ≤ q^5) (k : ℕ) :
    let μ := (bern V (rate (q^2) n)).independent (bern V (reciprocal (q^2) (Nat.pow_pos hq)))
    ∃ O, Trial μ O G univ (6*n*q^2) (4*G.W) ∧
      (∀ z, run O (6*n*q^2) (98*k) z ⊆ G.E ∧
        #(run O (6*n*q^2) (98*k) z) ≤ (98*k)*(98*(6*n*q^2))) ∧
      (draws μ (98*k)).prob (fun z => ¬ Spans G (run O (6*n*q^2) (98*k) z) univ (4*G.W))
        ≤ (n:ℝ)^2*(1/2:ℝ)^k := by
  obtain ⟨O,trial⟩ := random11 G hn hq h univ
  exact ⟨O,trial,trial.run_bound _,by simpa [sq] using trial.highProbability (by positivity) k⟩

theorem bernoulli10 (G : Graph V) :
    ∃ H, Spans G H univ (2*G.W) ∧ #H^2 ≤ (4*n)^2*n := by
  by_cases hn : 0 < n
  · obtain ⟨d,lo,hi⟩ := ceilRoot («n» := n) (k := 2) (by decide)
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at lo; omega)
    obtain ⟨O,sp,sz⟩ := random10 G hd lo
    obtain ⟨R,_,_,le⟩ := (bern V (reciprocal d hd)).small (fun R => (#(O R):ℝ))
    have s : #(O R) ≤ 2*n*d := by exact_mod_cast le.trans sz
    refine ⟨_,sp R,(Nat.pow_le_pow_left s 2).trans ?_⟩
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hi).trans (by apply le_of_eq; ring)
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

theorem bernoulli12 (G : Graph V) :
    ∃ H, Spans G H univ (8*G.W) ∧ #H^3 ≤ (32*n)^3*n := by
  by_cases hn : 0 < n
  · obtain ⟨d,lo,hi⟩ := ceilRoot («n» := n) (k := 3) (by decide)
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at lo; omega)
    obtain ⟨O,sp,sz⟩ := random12 G hd lo
    obtain ⟨R,_,_,le⟩ := (bern V (reciprocal d hd)).small (fun R => (#(O R):ℝ))
    have s : #(O R) ≤ 16*n*d := by exact_mod_cast le.trans sz
    refine ⟨_,sp R,(Nat.pow_le_pow_left s 3).trans ?_⟩
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hi).trans (by apply le_of_eq; ring)
  exact ⟨∅,emptyVertices _ _ _ hn,by simp⟩

end WA
