import CircularCuts
set_option autoImplicit false
namespace Bridge.Clean.FiniteScope
open Wing.Option Stretch
variable {n p k a b m C : Nat} {o : Bool}

theorem printed (opt : Optimal o n p k a) (h : k≤3) : Maximum o n p k a :=
  ⟨feasible opt.1,fun _ f => opt.2 _ ((unchanged h).mpr f)⟩

theorem lemma50 (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (opt : Optimal false n p k a) (dom : a≤2*p*k)
    (hyp : Universal n p (2*p*k) a m) : a≤1980*m := by
  by_cases h : 3≤k
  · have pos := Budget.baseline (by omega) hp opt
    exact ordinaryBound hn hp fit (by omega) hyp (feasible opt.1) h
  exact Stretch.lemma50 hn hp fit (printed opt (by omega)) dom hyp

theorem ordinary51 (hn : 2≤n) (hp : 0<p) (hk : 3≤k)
    (opt : Optimal false n p k a) (old : Offline.Opt n p b)
    (hyp : p≤n*n → ∃ m R, Offline.Value n p R ∧ Universal n p 2 1 m ∧ m≤C*R) :
    b≤a ∧ a≤(5940*C+3)*b := by
  obtain ⟨w,_,u⟩ := maximumExists false n p k (by omega)
  exact ⟨opt.2 _ (ordinaryAll old.1 _),Nat.le_trans (u.2 _ (feasible opt.1))
    (Origin.firstHalf hn hp hk u old hyp).2⟩

theorem ordered51 (ext : Fan.TriangleRemoval) (C : Nat) :
    ∃ N, ∀ n p k a b, N≤n → 0<n → 0<p → 5≤k → n < 2^(k+1) → Local n p C →
      Optimal true n p k a → Strong.Opt n p b →
      b≤a ∧ a≤(4099+4*cutoff C)*b := by
  obtain ⟨N,g⟩ := orderedLocal ext C
  refine ⟨N,?_⟩
  intro n p k a b large hn hp hk scale loc opt old
  obtain ⟨w,_,u⟩ := maximumExists true n p k hn
  exact ⟨opt.2 _ (orderedAll old.1 _),Nat.le_trans (u.2 _ (feasible opt.1))
    (g n p k w b large hn hp hk scale loc u old).2⟩
end Bridge.Clean.FiniteScope
