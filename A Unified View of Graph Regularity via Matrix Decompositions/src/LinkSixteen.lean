import LinkModelRuntime
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Model

open Finset GraphRegularity.Dynamic
theorem legal {v : DistQ n} (h : WL.Sized k v) (l : ∀ i, 0 ≤ v i) : Legal n (k+1) v :=
  ⟨h.mono (Nat.le_succ _),fun i => fits_bits (h i),l⟩
theorem sixteen :
    ∃ e : ℕ, ∀ {n k r s L q : ℕ} [NeZero n] (p : Params) (g : Fin n → Fin n → Bool)
      (v : DistQ n) (C : Fin r → Cut (Fin n)) (c : Fin r → ℝ) (H : Mat (Fin n)) {mass : ℝ},
    WL.Sized k p.row → WL.Sized k v → (∀ i, 0 < v i) →
    r ≤ s → (p.K:ℝ) ≤ L → 1/(p.eps:ℝ) ≤ q → 0 ≤ mass →
    (∀ a, H a = ∑ i, if inside (C i) a then c i else 0) →
    (∀ i, |c i| * (part (pack v) C univ (i,true) * part (pack v) C univ (i,false)) ≤ p.K * mass) →
    (∀ S, |rect (pack (graphQ g) - full (pack v) H) S| ≤ p.eps*mass/4) →
    ∀ m b : Bool, ∃ T : Finset (Fin n),
      (optimize m b).Runs (money n r (k+1) (exponent s L q) e) (sheet p (k+1) v C g) (answer m g T) ∧
      ∀ S : Finset (Fin n), halves m n S.card → halves m n T.card ∧
        signed b (Dynamic.score (pack (graphQ g)) S) ≤ signed b (Dynamic.score (pack (graphQ g)) T) + p.eps*mass := by
  obtain ⟨e,t⟩ := chargeBound
  refine ⟨e,?_⟩
  intro n k r s L q _ p g v C c H mass hp hv hd hr hk hq hm he hc herr m b
  have u := legal hp (by intro i;fin_cases i <;> simp [Params.row])
  have z := legal hv (fun i => (hd i).le)
  have f := optimizeT u z C g m b
  obtain ⟨h₁,h₂,h₃⟩ := Balanced.valid n
  have a : ∀ i, 0 < pack v i := by intro i;unfold pack;exact_mod_cast hd i
  have l := Key.Finish.sixteen g (A:=pack (graphQ g)) (fun _ => rfl) v (fun _ => rfl) a
    (Balanced.tree n) h₁ h₂ h₃ C c H p.epsPos p.nn hm he hc herr (input z _) m b
  exact ⟨_,f.mono (t hr hk hq),l.2.2⟩
end Model
end GraphRegularity.Gate.Trial.Handoff
