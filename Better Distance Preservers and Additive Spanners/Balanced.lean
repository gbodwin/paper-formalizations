import RealSweep
namespace Better.Balls
open Real
universe u

theorem substitution {n E : ℝ} (np : 0 < n) (ep : 0 < E) :
    let β := n^(3/7:ℝ)/E^(9/7:ℝ)
    n^(5/3:ℝ)/(β^(14/9:ℝ)*E) = n*E := by
  dsimp only
  apply le_antisymm
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul np.ne' ep.ne',log_div (by positivity) (by positivity),log_mul (by positivity) ep.ne',
      log_rpow np,log_rpow (by positivity),log_div (by positivity) (by positivity),
      log_rpow np,log_rpow ep]
    linarith

/-- Specialize the unbalanced procedure with the printed beta, retaining
the weighted sweep and the universal quantifier over its executions. -/
theorem balanced_real_sweep (conj : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ (a : ℕ) (C : ℝ), 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      2^a ≤ Fintype.card V → ∀ E : ℝ, 1 ≤ E → E ≤ (Fintype.card V:ℝ)^(1/3:ℝ) →
      let n := (Fintype.card V:ℝ)
      let β := n^(3/7:ℝ)/E^(9/7:ℝ)
      let T := ⌊β*n^ε⌋₊
      ∃ (b e D L : ℕ) (H : SimpleGraph V)
        (I : Initial G H a b D e L (internalFactor D) (b*e) (b^2*e)),
        ClassifiedReal E I (LargeAt E) ∧
        (∀ qs, ∃ P N, Counted I T qs P N) ∧
        ∀ qs P N, Counted I T qs P N → (∀ p, p ∈ qs) →
          ∃ (J : SimpleGraph V) (d : ℕ), Spans G (H ⊔ J) d ∧
            (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
            ((H ⊔ J).edgeSet.ncard:ℝ) ≤ C*n*E ∧ (d:ℝ) ≤ 129*β*n^ε := by
  obtain ⟨a,K,_,_,step⟩ := real_sweep conj (show 0 < ε/29 by positivity)
  rw [show 29*(ε/29)=ε by ring] at step
  let M := (1+2*((2*K+internalK a:ℕ):ℝ))
  refine ⟨a,(M+10*K)*4^a,by unfold M;positivity,?_⟩
  intro V inst G size E he hi
  let n := (Fintype.card V:ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.one_le_pow a 2 (by decide)).trans size
  have np : 0 < n := by linarith
  have ep : 0 < E := by linarith
  have hb := base_large hn he hi _ (le_refl (9/7:ℝ))
  obtain ⟨b,e,D,H,I,_,_,_,_,_,_,_,cl,_,_,init,err,ex,all⟩ := step G size _ E hb he
  refine ⟨b,e,D,_,H,I,cl,ex,?_⟩
  intro qs P N run done
  obtain ⟨_,J,_,cost,pay,span⟩ := all qs P N run
  refine ⟨J,_,span done,pay,?_,err⟩
  rw [SimpleGraph.edgeSet_sup]
  apply (Nat.cast_le.mpr (Set.ncard_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add init cost).trans
  have h := substitution np ep
  dsimp only at h
  rw [h]
  have add := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(K:ℝ)*4^a*n by positivity)
  change M*E*(4^a*n)+ (2*K*4^a*n + 8*K*4^a*(n*E)) ≤ (M+10*K)*4^a*n*E
  linarith only [add]
end Better.Balls
