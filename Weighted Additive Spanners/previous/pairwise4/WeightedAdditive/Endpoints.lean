import WeightedAdditive.Clique
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V]

/-- The paper's unweighted initialization lemma, using just its degree invariant. -/
theorem lemma1 (unit : ∀ e ∈ G.E, G.w e = 1) (sub : F ⊆ G.E)
    (degree : ∀ u v, s(u,v) ∈ G.E → s(u,v) ∉ F → d ≤ #(nbr F u))
    (p : Path G F x y a i A Z) (h : Tight G x y a) :
    i*d ≤ 3*#(around F Z) := by
  refine theorem5 ⟨sub,?_⟩ p h
  intro u v he hn
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq (degree u v he hn)
  refine ⟨R,hc,?_⟩
  intro r hr
  have e := mem_nbr.mp (hR hr)
  exact ⟨e, by rw [unit _ (sub e),unit _ he]⟩

/-- At p=n², n=q⁷, d=q⁴, the printed first rate in Theorem 8 exceeds one. -/
theorem invalid8 {q : ℕ} (h : 1 < q) :
    ((q^7)^2 : ℕ) = (q^2)^7 ∧
    1 < (((q:ℝ)^2)^2)^2 / (q:ℝ)^7 := by
  refine ⟨by ring,?_⟩
  have h' : 1 < (q:ℝ) := by exact_mod_cast h
  rw [lt_div_iff₀ (by positivity),one_mul]
  calc
    _ < (q:ℝ)^7 * q := lt_mul_of_one_lt_right (by positivity) h'
    _ = _ := by ring

local notation "n" => Fintype.card V

/-- A concrete high-probability specialization with ceiling scale and strict n⁻² error. -/
theorem whp11 (G : Graph V) (hn : 0 < n) :
    let k := 4 * (Nat.log 2 n + 1)
    ∃ q : ℕ, ∃ hq : 0 < q, n ≤ q^5 ∧ q^5 ≤ 2^5*n ∧
      let μ := (bern V (rate (q^2) n)).independent (bern V (reciprocal (q^2) (Nat.pow_pos hq)))
      ∃ O, Trial μ O G univ (6*n*q^2) (4*G.W) ∧
        (∀ z, run O (6*n*q^2) (98*k) z ⊆ G.E ∧
          #(run O (6*n*q^2) (98*k) z)^5 ≤ (230496*k)^5 * n^7) ∧
        (draws μ (98*k)).prob (fun z => ¬ Spans G (run O (6*n*q^2) (98*k) z) univ (4*G.W))
          < 1 / (n:ℝ)^2 := by
  intro k
  obtain ⟨q,lo,hi⟩ := ceilRoot («n» := n) (k := 5) (by decide)
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at lo; omega)
  obtain ⟨O,trial,sz,f⟩ := amplified11 G hn hq lo k
  refine ⟨q,hq,lo,hi,O,trial,fun z => ⟨(sz z).1,?_⟩,f.trans_lt ?_⟩
  · apply (Nat.pow_le_pow_left (sz z).2 5).trans
    rw [mul_pow,mul_pow 98 (6*n*q^2),mul_pow (6*n),show (q^2)^5 = (q^5)^2 by ring]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)))).trans
    apply le_of_eq
    ring
  · have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have t : (n:ℝ)^4 < (2:ℝ)^k := by
      have e : n^4 < 2^k := by
        rw [show k = (Nat.log 2 n+1)*4 by unfold k; omega,pow_mul]
        exact Nat.pow_lt_pow_left b (by decide)
      exact_mod_cast e
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

end WA
