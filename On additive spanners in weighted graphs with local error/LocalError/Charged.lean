import LocalError.TapeAll
namespace LocalError.Bernoulli
variable {V : Type} [Fintype V] {d j : ℕ}

theorem cubicBill (vs : List V) [DecidableEq V] (hd : vs.Nodup) (hv : vs.toFinset = .univ)
    (f : Stack V d j) (hl : d ≤ Fintype.card V) :
    let n := Fintype.card V
    stackBill vs f ≤ j*(1600*(6 + (3*n+1)*(4*(n*n+n)))) := by
  intro n
  apply (stackPaid vs hd hv f).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold limit
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hu (t k : ℕ) (h : t ≤ n) : horizon n t k ≤ 2*(n*n+n) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ((min_le_right k t).trans h)) h)
  have h := Nat.add_le_add (hu n (6*d) le_rfl) (hu (d*1) 6 (by simpa using hl))
  exact h.trans (by omega)

theorem stacksExist (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) (hd : 0 < d) (hn : 0 < Fintype.card V) :
    0 < Fintype.card (Stack V d j) := by
  simp only [Stack,PairTape,Tape,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  positivity
end LocalError.Bernoulli
namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

theorem chargedAll (N : Network V) (vs : List V) (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ Fintype.card V) (he : Fintype.card V ≤ r^5)
    (hj : (Fintype.card V)^2 < 128^j) :
    let n := Fintype.card V
    ∃ (K : Finset V → Finset V → Finset (Sym2 V)) (f : Stack V (r^2) j),
      N.Spans univ (stackGraph vs K f) 4 ∧
      (stackGraph vs K f).card ≤ j*(244800*(n*r^2)) ∧
      stackBill vs f ≤ j*(1600*(6 + (3*n+1)*(4*(n*n+n)))) := by
  intro n
  obtain ⟨K,E,hf,hb,hg⟩ := N.tapeAll vs hdv hvs r j hr hl he
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hp := stacksExist V j hd (hd.trans_le hl)
  have hne : ¬ (univ : Finset (Stack V (r^2) j)) ⊆ E := by
    intro h
    have hh := card_le_card h
    rw [card_univ] at hh
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hh).trans hf)) (Nat.mul_lt_mul_of_pos_right hj hp)
  obtain ⟨f,_,ht⟩ := not_subset.mp hne
  refine ⟨K,f,hg f ht,?_,cubicBill vs hdv hvs f hl⟩
  have h := (hb f).2.2
  rw [← mul_assoc blocks] at h
  exact h
end LocalError.Network
