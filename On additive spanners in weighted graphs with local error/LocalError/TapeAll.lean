import LocalError.Exhaustion
namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def blocks : ℕ := 1600

theorem blockBound : 128*323^blocks ≤ 324^blocks := by
  rw [show blocks = 200*8 by rfl,pow_mul,pow_mul]
  decide

abbrev Stack (V : Type) [Fintype V] (d j : ℕ) := Fin j → Fin blocks → PairTape V d

def stackBill (vs : List V) {d j : ℕ} (f : Stack V d j) :=
  ∑ i, ∑ l, bill vs (f i l)

def stackGraph (vs : List V) (K : Finset V → Finset V → Finset (Sym2 V))
    {d j : ℕ} (f : Stack V d j) :=
  univ.biUnion fun i => univ.biUnion fun l =>
    if completed vs (f i l) then K (picked vs (f i l).1) (picked vs (f i l).2) else ∅

theorem stackPaid (vs : List V) (hd : vs.Nodup) (hv : vs.toFinset = univ) {d j : ℕ}
    (f : Stack V d j) :
    stackBill vs f ≤ j*(blocks*limit (Fintype.card V) d) := by
  apply (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun l _ => pairPaid hd hv (f i l)))).trans
  simp

theorem completedBound (d : ℕ) (hd : 0 < d) (hn : 0 < Fintype.card V) :
    Fintype.card (PairTape V d) ≤
      4*(passed V (Fintype.card V) (6*d) ×ˢ passed V (d*1) 6).card := by
  rw [Fintype.card_prod,card_product]
  apply (Nat.mul_le_mul (halfPass (6*d) hn hn) (halfPass 6 (Nat.mul_pos hd Nat.one_pos) hn)).trans
  exact le_of_eq (by ring)

end LocalError.Bernoulli
namespace LocalError.Network
open Finset Bernoulli
variable {V : Type} [Fintype V] [DecidableEq V]

/-- All tapes count, including exhausted tapes. The charge is for the two
sampling calls per trial. Graph construction is specified by witnesses. -/
theorem tapeAll (N : Network V) (vs : List V) (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ Fintype.card V) (he : Fintype.card V ≤ r^5) :
    ∃ (K : Finset V → Finset V → Finset (Sym2 V)) (E : Finset (Stack V (r^2) j)),
      128^j * E.card ≤ (Fintype.card V)^2 * Fintype.card (Stack V (r^2) j) ∧
      (∀ f : Stack V (r^2) j, stackBill vs f ≤ j*(blocks*limit (Fintype.card V) (r^2)) ∧
        N.Valid (stackGraph vs K f) ∧
        (stackGraph vs K f).card ≤ j*(blocks*(153*(Fintype.card V*r^2)))) ∧
      ∀ f, f ∉ E → N.Spans univ (stackGraph vs K f) 4 := by
  let n := Fintype.card V
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hn := hd.trans_le hl
  have ht : n ≤ r^2*(r^2*(n/r^4+1)) := by
    rw [← mul_assoc,show r^2*r^2 = r^4 by ring]
    exact (Nat.lt_mul_div_succ n (by positivity : 0 < r^4)).le
  have hcap : 2*(r^2*1) ≤ n*6 := by unfold n;omega
  have he' : n ≤ 2*r^3*(r^2*1) := by
    apply he.trans
    rw [show 2*r^3*(r^2*1) = 2*r^5 by ring]
    omega
  have hk : r^3*r^3*(n/r^4) ≤ n*r^2 := by
    calc
      r^3*r^3*(n/r^4) = r^4*(n/r^4)*r^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le n _)
  obtain ⟨K,T⟩ := N.tapeFour vs hdv hvs univ (r^2) (r^3) 0 (n/r^4) 1 hn
    Nat.one_pos le_rfl ht he' hcap (by simp) hk
  have hs (x : PairTape V (r^2)) : completed vs x = true ↔
      x ∈ (passed V n (6*r^2) ×ˢ passed V (r^2*1) 6) := by
    simp only [completed,Bool.and_eq_true,passes hdv hvs,mem_product,n]
  have amp := T.exhaustion blocks blockBound (completed vs) hs (completedBound _ hd hn)
  obtain ⟨_,_,hb,E,_,hf,hg⟩ := amp.repeatBound j
  have hu : Fintype.piFinset (δ := fun _ : Fin j => Fin blocks → PairTape V (r^2))
      (fun _ => univ) = univ := by ext f; simp
  rw [hu,card_univ,card_univ,Fintype.card_prod,← pow_two] at hf
  rw [hu] at hb hg
  exact ⟨K,E,hf,fun f => ⟨stackPaid vs hdv hvs f,hb f (mem_univ _)⟩,
    fun f h => hg f (mem_univ _) h⟩
end LocalError.Network
