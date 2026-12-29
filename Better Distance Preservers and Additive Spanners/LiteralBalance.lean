import Eligible
import Balanced
namespace Better.Balls
open Real
universe u

/-- Balanced spanner after correcting only the nonintegral output radius.
Every eligible unordered pair suffices. The density, starting potential,
growth tests, labels and price comparison use the real parameters. -/
theorem balanced_literal (conj : PreserverConjecture.{u}) {ε : ℝ} (pos : 0 < ε) :
    ∃ (a : ℕ) (C : ℝ), 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      2^a ≤ Fintype.card V → ∀ E : ℝ, 1 ≤ E → E ≤ (Fintype.card V:ℝ)^(1/3:ℝ) →
      let n := (Fintype.card V:ℝ)
      let β := n^(3/7:ℝ)/E^(9/7:ℝ)
      let T := ⌊β*n^ε⌋₊
      Nonempty (Allocation G β E a) ∧ ∀ A : Allocation G β E a,
      ∃ (b e D L : ℕ) (H : SimpleGraph V)
        (I : ReadyAt G H a b D e L),
        Implements A I ∧
        (∀ qs, ∃ P N, Counted I T qs P N) ∧
        ∀ qs P N, Counted I T qs P N → Visits G A.B qs →
          ∃ (J : SimpleGraph V) (d : ℕ), Spans G (H ⊔ J) d ∧
            (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
            ((H ⊔ J).edgeSet.ncard:ℝ) ≤ C*n*E ∧ (d:ℝ) ≤ 129*β*n^ε := by
  obtain ⟨a,K,L,_,_,step⟩ := literal_sweep conj (show 0 < ε/26 by positivity)
  rw [show 26*(ε/26)=ε by ring] at step
  let M := (1+2*((2*K+internalK 1+L:ℕ):ℝ))
  refine ⟨a,(M+10*K)*4^a,by unfold M;positivity,?_⟩
  intro V inst G size E he hi
  let n := (Fintype.card V:ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (Nat.one_le_pow a 2 (by decide)).trans size
  have np : 0 < n := by linarith
  have ep : 0 < E := by linarith
  have hb := base_large hn he hi _ (le_refl (9/7:ℝ))
  obtain ⟨existsA,byChoice⟩ := step G size _ E hb he
  refine ⟨existsA,?_⟩
  intro A
  obtain ⟨b,e,D,H,I,_,_,_,_,_,_,_,cl,_,_,init,err,ex,all⟩ := byChoice A
  refine ⟨b,e,D,_,H,I,cl,ex,?_⟩
  intro qs P N run done
  obtain ⟨_,J,sub,cost,pay,_⟩ := all qs P N run
  have sp := (count_iff.mpr ⟨N,run⟩).eligible (by rw [cl.2.1];exact done) sub pay
  refine ⟨J,_,sp,pay,?_,err⟩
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
