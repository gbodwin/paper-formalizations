import VFTEmulators.FaultSearch
import VFTEmulators.Greedy

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} {A G H : Graph V} {F : Finset V} {w : Weight V}
    {x y : V} {a c : ℝ≥0∞} {k f : ℕ}

theorem light_walk (sub : A ⊆ G) (light : ∀ u v, Adj A u v → w u v ≤ c)
    (p : Route A unitW F x y a) : dist G w F x y ≤ a*c := by
  induction p with
  | nil h => rw [self G w h,zero_mul]
  | @cons u v z b hu edgeA q ih =>
    rw [add_mul,unitW,one_mul]
    exact (tri G w F u v z).trans
      (add_le_add ((edge w hu q.start (edgeA.mono sub)).trans (light _ _ edgeA)) ih)

theorem light_expansion (sub : A ⊆ G) (light : ∀ u v, Adj A u v → w u v ≤ c)
    (p : Route H (dist A unitW F) F x y a) (finite : a < ∞) :
    cost G H w F x y ≤ a*c := by
  induction p with
  | nil h => rw [cost,self _ _ h,zero_mul]
  | @cons u v z b hu e q ih =>
    obtain ⟨m,n⟩ := ENNReal.add_lt_top.mp finite
    obtain ⟨j,eq,path⟩ := attained (fun _ _ _ => unit_nat) m
    rw [add_mul,eq]
    exact (tri H _ F u v z).trans
      (add_le_add ((edge _ hu q.start e).trans (light_walk sub light path)) (ih n))

theorem prefix_price (sub : A ⊆ G) (light : ∀ u v, Adj A u v → w u v ≤ c)
    (short : cost A H unitW F x y ≤ k) : cost G H w F x y ≤ (k : ℝ≥0∞)*c := by
  have finite := lt_of_le_of_lt short (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))
  obtain ⟨j,eq,path⟩ := attained (fun _ _ _ => repriced_nat) finite
  have le : (j : ℝ≥0∞) ≤ k := eq.ge.trans short
  exact (light_expansion sub light path (le.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)))).trans (mul_le_mul' le le_rfl)

theorem weighted_skip [DecidableEq V] [Fintype V] (sub : A ⊆ G) (test : Adj A x y)
    (light : ∀ u v, Adj A u v → w u v ≤ w x y) (hk : 1 ≤ k)
    (skip : findFaultSet A H x y k f = false) :
    covered G H w f (2*k-1) x y := by
  intro F hf hx hy
  apply prefix_price sub light
  by_contra fail
  have yes := lemma_4_3 test hk hf hx hy fail
  rw [skip] at yes
  contradiction

end
end VFTEmulators
