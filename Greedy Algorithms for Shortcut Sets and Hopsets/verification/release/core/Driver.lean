import Physical
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

open Finset ChainCoverFlow.SparseInput
variable {k : ℕ}

theorem choice (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (k : ℕ) (active : ¬T.stopped (D c) (supply c k)) :
    ∃ e ∈ candidates T.G, supply c (k+1) = insert e (supply c k) ∧
      RecordsChoice c k e.1.val e.2.val ∧
      ∀ f ∈ candidates T.G, T.potential (supply c (k+1)) < T.potential (insert f (supply c k)) ∨
        (T.potential (supply c (k+1)) = T.potential (insert f (supply c k)) ∧
        e.1.val*c.n+e.2.val ≤ f.1.val*c.n+f.2.val) := by
  have M := physical ok hn L k
  have A := all_rows (space c) (initial ok hn L) k
  have hl : live c (snapshot c k) := by
    by_contra h
    exact active ((live_iff M A (level ok hn L k)).mp h)
  obtain ⟨i,j,ch⟩ := (one_round (space c) k (awake ok hn L k active)
    (rows_safe (space c) A.toInputRows)).1 hl
  let a : Fin c.n := ⟨i,ch.first.row⟩
  let b : Fin c.n := ⟨j,ch.first.col⟩
  have he := (candidate ok hn L k a b).mp ch.first.valid
  refine ⟨(a,b),he,insert_eq ch,ch,?_⟩
  rintro ⟨u,v⟩ hf
  have opt := ch.first.optimal _ u.isLt _ v.isLt ((candidate ok hn L k u v).mpr hf)
  have hs (x y : Fin c.n) (e : (x,y) ∈ candidates T.G) :
      score c (tested c k) x.val y.val = T.potential (insert (x,y) (supply c k)) := score_eq M A x y e
  rw [insert_eq ch,← hs a b he,← hs u v hf]
  exact opt

theorem best_root {q n : ℕ} (h : Nat.nthRoot 3 q ≤ n) : best q n = Nat.nthRoot 3 q := by
  have b := best_spec q n
  apply le_antisymm
  · apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    simpa only [pow_succ,pow_zero,one_mul] using b.2.1
  · exact b.2.2 _ h (by simpa only [pow_succ,pow_zero,one_mul] using
      (Nat.pow_nthRoot_le (.inl (by decide : 3 ≠ 0)) : Nat.nthRoot 3 q ^ 3 ≤ q))

theorem exact_cutoff (c : Config) : D c = Nat.nthRoot 3 c.n := by
  apply best_root
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))

theorem exact_width (ok : Valid c) (hn : 8 ≤ c.n) :
    register (start c) 1 = Nat.nthRoot 3 (8*c.n^2) := by
  rw [(prepared (space c) ok hn).2.2.1,Nat.mul_assoc,← pow_two]
  exact best_root (population_halving_printed_scales c.n hn).2.2.1

theorem move (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (k : ℕ) (active : ¬T.stopped (D c) (supply c k)) :
    ∃ e ∈ candidates T.G, supply c (k+1) = insert e (supply c k) ∧
        ∀ f ∈ candidates T.G, T.potential (supply c (k+1)) ≤ T.potential (insert f (supply c k)) := by
  obtain ⟨e,he,eq,_,opt⟩ := choice ok hn L k active
  exact ⟨e,he,eq,fun f hf => (opt f hf).elim le_of_lt (fun h => h.1.le)⟩

theorem halts (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (width : l ≤ register (start c) 1) :
    ∃ k < passes c, T.stopped (D c) (supply c k) := by
  obtain ⟨hd,_,_,hm,_⟩ := population_halving_printed_scales c.n hn
  rw [exact_width ok hn] at width
  rw [← exact_cutoff] at hd hm
  refine every_trace T (D c) hd ?_ (width.trans (hm.trans (Nat.mul_le_mul_right _ (by decide))))
    (supply c) (fun i => (physical ok hn L i).legal) (hold ok hn L) (move ok hn L)
  rw [exact_cutoff]
  exact (Nat.lt_pow_nthRoot_add_one (by decide) _).le

theorem stable (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅)
    (stop : T.stopped (D c) (supply c k)) (t : ℕ) (ht : k ≤ t) : supply c t = supply c k := by
  induction ht with
  | refl => rfl
  | step _ ih => exact (hold ok hn L _ (by rw [ih]; exact stop)).trans ih

end ShortcutRAM.Pre
