import Driver
import Certificate
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

open ChainCoverFlow.SparseInput Finset

theorem budget (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (width : l ≤ register (start c) 1) :
    (supply c (passes c)).card ≤ T.K*c.n+2^130*c.n+2 := by
  classical
  obtain ⟨hd,_,_,hm,_⟩ := population_halving_printed_scales c.n hn
  rw [exact_width ok hn] at width
  rw [← exact_cutoff] at hd hm
  have hn' : c.n ≤ (D c+1)^3 := by
    rw [exact_cutoff]; exact (Nat.lt_pow_nthRoot_add_one (by decide) _).le
  let B := 2*(2^126*T.important.card/(D c)^2+1)
  have stop : T.stopped (D c) (supply c B) := by
    let A := T.algorithm (D c) hd
    let X : ℕ → A.State := fun k => ⟨supply c k,(physical ok hn L k).legal⟩
    apply A.trace_stopped_after_cubic_budget X _ _ T.important.card (D c) (2^126)
      (by omega) (by decide) (T.step_cubic_bounds_of_candidate _ hd _
        (T.active_candidate _ hd (by simpa using hn')))
    · intro k
      by_cases st : A.stopped (X k).1
      · rw [A.step_of_stopped _ st]
        exact le_of_eq (congrArg T.potential (hold ok hn L k st))
      obtain ⟨_,_,_,h⟩ := move ok hn L k st
      rw [FiniteThresholdGreedy.System.step,dite_eq_left st]
      exact h _ (A.bestEdge _ st).property.1
    · intro k st
      change T.stopped (D c) (supply c (k+1))
      rw [hold ok hn L k st]; exact st
  have bc : B ≤ 2^130*c.n+2 := by
    have hcount : T.important.card ≤ c.n*(8*D c^2) :=
      (show T.important.card ≤ c.n*l from by simpa using T.important_card).trans
        (Nat.mul_le_mul_left _ (width.trans (hm.trans (Nat.mul_le_mul_right _ (by decide)))))
    have hdiv := Nat.div_le_div_right (c:=D c^2) (Nat.mul_le_mul_left (2^126) hcount)
    rw [show 2^126*(c.n*(8*D c^2)) = (2^129*c.n)*D c^2 by ring,
      Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hdiv
    unfold B; omega
  have bound (k : ℕ) : (supply c k).card ≤ T.K*c.n+k := by
    induction k with
    | zero =>
      rw [supply_first L,Nat.add_zero]
      simpa only [ChainDistance.Context.base,Fintype.card_fin] using
        ChainNormalization.union_card_le T.chains T.disjoint T.witnesses
    | succ k ih =>
      by_cases st : T.stopped (D c) (supply c k)
      · rw [hold ok hn L k st]; omega
      obtain ⟨e,_,eq,_⟩ := move ok hn L k st
      rw [eq]; exact (card_insert_le _ _).trans (by omega)
  by_cases h : B ≤ passes c
  · rw [stable ok hn L stop _ h]; have := bound B; omega
  have := bound (passes c); omega

def out (c : Config) := (run c.n c.input).1
def printed (c : Config) (u v : ℕ) := ∃ j < rd (out c) 24 0, PairAt (out c) j u v

theorem serialized (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (a b : Fin c.n) : printed c a.val b.val ↔ (a,b) ∈ supply c (passes c) := by
  let k := passes c
  have enc : Encodes c (states c k).1 (out c) := (io_and_work c hn ok).2.1
  have bit := (all_rows (space c) (initial ok hn L) k).bits 13 (by decide) (a.val*c.n+b.val)
  rw [bank] at bit
  have iff : selected c (states c k).1 (a.val*c.n+b.val) ↔ (a,b) ∈ supply c k := by
    rw [pair,selected,(space c).fits (by omega : rd (states c k).1 13 (a.val*c.n+b.val) ≤ _+4*c.n*c.n*c.n)]
  constructor
  · rintro ⟨j,hj,x,y⟩
    obtain ⟨u,_,v,_,sel,_,p,q⟩ := enc.backward j hj
    have e := p.symm.trans x
    have f := q.symm.trans y
    rw [e,f] at sel
    exact iff.mp sel
  · intro h
    exact ⟨_,enc.forward _ a.isLt _ b.isLt (iff.mpr h)⟩

theorem result (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (width : l ≤ register (start c) 1)
    (covering : ChainCover.IsCover T (c.n/register (start c) 1)) :
    let J := supply c (passes c)
    (run c.n c.input).2 ≤ 20*c.input.size+2^147*c.n^5 ∧
    (∀ a b : Fin c.n, printed c a.val b.val ↔ (a,b) ∈ J) ∧
    J ⊆ candidates T.G ∧ J.card ≤ T.K*c.n+2^130*c.n+2 ∧
    T.stopped (Nat.nthRoot 3 c.n) J ∧
    (∀ s t, Reachable (DirectedPaths.augment T.G J) s t ↔ Reachable T.G s t) ∧
    ∀ s t, Reachable T.G s t →
      hopDist (DirectedPaths.augment T.G J) s t ≤ 7*Nat.nthRoot 3 c.n+4 := by
  intro J
  have M := physical ok hn L (passes c)
  obtain ⟨k,hk,hstop⟩ := halts ok hn L width
  have st : T.stopped (Nat.nthRoot 3 c.n) J := by
    unfold J
    rw [stable ok hn L hstop _ hk.le,← exact_cutoff]
    exact hstop
  refine ⟨(io_and_work c hn ok).1,serialized ok hn L,M.legal,budget ok hn L width,st,
    reachable_augment_iff _ _ M.legal,?_⟩
  have base : T.base ∪ J = J := by
    ext ⟨a,b⟩
    rw [← M.chosen,bank,pair]
  intro s t hr
  obtain ⟨p,hp,hb⟩ := T.stopped_hop_bound covering M.legal st hr
  rw [base] at hp
  apply (hopDist_le_walk _ _ hp).trans
  rw [exact_width ok hn] at hb
  have h := (population_halving_printed_scales c.n hn).2.2.2.2
  omega
end ShortcutRAM.Pre
