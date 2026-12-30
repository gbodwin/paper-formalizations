import Chain515
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Rates515
variable {V : Type} [Fintype V] {γ R j : ℕ} {a : ℝ}

theorem firstMean (p : ℕ → ℝ) (hj : 1 ≤ j) (f : Finset V → ℝ) :
    chain p j (fun s => f (pool s 1)) = avg univ (p 0) f := by
  cases j with
  | zero => omega
  | succ k => exact stable p (Nat.zero_le k) (fun _ B => f B)

theorem one (hn : 0 < Fintype.card V) (hg : 0 < γ) (hR : 0 < R)
    (ha : a = growthRate (Fintype.card V) γ (j+1) R) :
    target (Fintype.card V) γ R a (j+1) = 1 := by
  rw [target,ha,rate_pow hg,ite_eq_right (by omega),div_self (by positivity)]

/-- No assumption on the mean of the base is hidden here. Add that mean
from 5.12 to the expected extra entries. The first two samples are
independent. Higher samples use the prescribed ratios, clipped at one. -/
theorem randomized (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ)
    (hn : 0 < Fintype.card V) (hg : 0 < γ) (hj : 1 ≤ j)
    (hR : (j+1)*(2*γ) ≤ R) (ha : a = growthRate (Fintype.card V) γ (j+1) R) :
    ∃ H : Finset V → History V → Edges V,
      (∀ A s, E A ⊆ H A s ∧ ∃ T : Walk13.System G (subgraph G (H A s)) (j+1) R γ,
        T.centers 1 = A ∧ ∀ i, 1 ≤ i → i ≤ j → T.centers (i+1) = pool s i) ∧
      avg univ (1/a^γ) (fun A => chain (prob (Fintype.card V) γ R a) j
        (fun s => ((H A s).card:ℝ))) ≤
        avg univ (1/a^γ) (fun A => ((E A).card:ℝ)) +
        (4*(4*γ+1:ℝ)*(Fintype.card V*a)) + (j+2:ℝ)*Fintype.card V +
        ((j:ℝ)+1)*(Real.exp 1 * (Fintype.card V*a)) := by
  let n := Fintype.card V
  let p := prob n γ R a
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have ha' : 1 < a := by
    have hnum : 0 < numerator (j+1) := by rw [num_step hj];omega
    have hd := denPositive hg (j+1)
    have hv : 1 < R := lt_of_lt_of_le (by nlinarith) hR
    rw [ha,growthRate]
    have b := Real.one_lt_rpow (show (1:ℝ) < R by exact_mod_cast hv)
      (show 0 < highH γ (j+1) by unfold highH; positivity)
    exact b.trans_le (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by exact_mod_cast hn) (by positivity)))
  have ht := one hn hg hr ha
  have ok : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := fun t =>
    ⟨(legal hn hr ha' γ t).1.le,(legal hn hr ha' γ t).2⟩
  obtain ⟨P,hP,cP⟩ := Independent13.balanced G E base ha' hg
  let D (A : Finset V) (s : History V) := E A ∪ P A (pool s 1)
  choose H sub cost fit using fun A s =>
    build G A s hj (D A s) (hP A (pool s 1)).2.2 R
  refine ⟨H,fun A s => ⟨subset_union_left.trans (sub A s),fit A s⟩,?_⟩
  have tot : (∑ i ∈ range (j+1), chain p j (fun s =>
      (billAt G j (R+2*γ) i s:ℝ))) ≤ ((j:ℝ)+1)*(Real.exp 1 * (n*a)) := by
    simpa only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      sum_le_card_nsmul (range (j+1)) (fun i => chain p j
        (fun s => (billAt G j (R+2*γ) i s:ℝ)))
        (Real.exp 1 * (n*a)) (fun i hi =>
         meanCost G hn hr hR ha' ht (by simpa using hi))
  obtain ⟨r1,r2,r3,_,_⟩ := Independent13.rates ha' hg
  calc
    _ ≤ avg univ (1/a^γ) (fun A =>
        ((E A).card:ℝ) + avg univ (1/a^(2*γ+1)) (fun B => ((P A B).card:ℝ)) +
        (j+2:ℝ)*n + ((j:ℝ)+1)*(Real.exp 1 * (n*a))) := by
      apply Promote.mono (r1.trans r2).le r3.le
      intro A _
      calc
        _ ≤ chain p j (fun s => ((E A).card:ℝ) + ((P A (pool s 1)).card:ℝ) +
            (j+2:ℝ)*n + ∑ i ∈ range (j+1), (billAt G j (R+2*γ) i s:ℝ)) := by
          apply Promote.compare p ok
          intro s
          have g := (cost A s).trans (Nat.add_le_add_right
            (Nat.add_le_add_right (card_union_le (E A) (P A (pool s 1))) _) _)
          exact_mod_cast g
        _ ≤ _ := by
          rw [linear,linear,linear,constant,constant,
            firstMean p hj (fun B => ((P A B).card:ℝ)),
            sum_chain p j (j+1) (fun i s => (billAt G j (R+2*γ) i s:ℝ))]
          exact add_le_add (le_of_eq rfl) tot
    _ ≤ _ := by
      simp only [Promote.add,Promote.const]
      exact add_le_add (add_le_add (add_le_add le_rfl cP) le_rfl) le_rfl
end Rates515
end
