import LocalError.FourTrial
namespace LocalError.DP
open Finset SimpleGraph Network Ordered Bernoulli
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
    {w : Sym2 V → ℚ} {vs : List V}

def mapAt (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
    (w : Sym2 V → ℚ) (r : ℕ) :=
  graphMap G vs w (r^2) (Fintype.card V / r^4)

theorem stack_spec (hdv : vs.Nodup) (hvs : vs.toFinset = univ)
    (hw : ∀ e, (w e : ℝ) = N.w e) (P : Finset (V × V))
    (r j : ℕ) (hr : 0 < r) (hl : r^2 ≤ 3 * Fintype.card V) (he : Fintype.card V ≤ r^5) :
    let K := mapAt N.G vs w r
    ∃ E : Finset (Stack V (r^2) j),
      128^j * E.card ≤ P.card * Fintype.card (Stack V (r^2) j) ∧
      (∀ f : Stack V (r^2) j, N.Valid (stackGraph vs K f) ∧
        (stackGraph vs K f).card ≤ j*(blocks*(153*(Fintype.card V*r^2)))) ∧
      ∀ f, f ∉ E → N.Spans P (stackGraph vs K f) 4 := by
  intro K
  let n := Fintype.card V
  have hd : 0 < r^2 := Nat.pow_pos hr
  have hn : 0 < Fintype.card V := by omega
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
  have T := trial_spec hdv hvs hw P (r^2) (r^3) (n/r^4) hn ht he' hcap hk
  have hs (x : PairTape V (r^2)) : completed vs x = true ↔
      x ∈ (passed V n (6*r^2) ×ˢ passed V (r^2*1) 6) := by
    simp only [completed,Bool.and_eq_true,passes hdv hvs,mem_product,n]
  have amp := T.exhaustion blocks blockBound (completed vs) hs (completedBound _ hd hn)
  obtain ⟨_,_,hb,E,_,hf,hg⟩ := amp.repeatBound j
  have hu : Fintype.piFinset (δ := fun _ : Fin j => Fin blocks → PairTape V (r^2))
      (fun _ => univ) = univ := by ext f; simp
  rw [hu,card_univ] at hf
  rw [hu] at hb hg
  exact ⟨E,hf,fun f => hb f (mem_univ _),fun f h => hg f (mem_univ _) h⟩
end LocalError.DP
