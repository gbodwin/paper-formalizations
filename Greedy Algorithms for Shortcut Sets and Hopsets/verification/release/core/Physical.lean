import Objective
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

open Finset
variable {k : ℕ}

def supply (c : Config) (k : ℕ) : Finset (Fin c.n × Fin c.n) :=
  univ.filter fun p => rd (states c k).1 13 (p.1.val*c.n+p.2.val) ≠ 0

theorem pair (c : Config) (k : ℕ) (a b : Fin c.n) :
    (a,b) ∈ supply c k ↔ rd (states c k).1 13 (a.val*c.n+b.val) ≠ 0 := by
  simp [supply]

theorem bank (c : Config) (k j : ℕ) :
    rd (before c k) 13 j = rd (states c k).1 13 j := read_other (by decide : 0%256 ≠ 13%256)

theorem supply_first (L : Layout c T (start c) ∅) : supply c 0 = T.base := by
  ext ⟨a,b⟩
  rw [pair]
  change rd (start c) 13 _ ≠ 0 ↔ _
  simpa only [union_empty] using L.chosen a b

def D (c : Config) := best c.n c.n

theorem level (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅) (k : ℕ) :
    word c (register (before c k) 2) = D c := by
  have h := space c
  have A := initial ok hn L
  induction k with
  | zero =>
    have := (best_spec c.n c.n).1
    rw [before,get_other h (by decide) (by decide)]
    change word c (register (start c) 2) = _
    rw [(prepared h ok hn).2.2.2,h.fits (by omega : best c.n c.n ≤ _+4*c.n*c.n*c.n)]
    rfl
  | succ k ih => rw [(round_grows h (all_rows h A k)).threshold,ih]

theorem physical (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅) (k : ℕ) :
    Model c T (before c k) (supply c k) := by
  have h := space c
  have A := initial ok hn L
  have aux (i : ℕ) (b : ℕ) (hb : Frozen b) (j : ℕ) :
      rd (before c i) b j = rd (start c) b j :=
    (read_other (Ne.symm (unaffected hb).2)).trans (frozen _ _ _ _ hb)
  have hs : T.base ⊆ supply c k ∧ supply c k ⊆ candidates T.G := by
    induction k with
    | zero =>
      rw [supply_first L]
      exact ⟨Subset.rfl,by simpa using T.augmentation_legal L.legal⟩
    | succ k ih =>
      have F := round_grows h (all_rows h A k)
      have grow : supply c k ⊆ supply c (k+1) := by
        rintro ⟨a,b⟩ ha
        rw [pair,← bank] at ha ⊢
        rcases F.changeAt (a.val*c.n+b.val) with z|z <;> omega
      refine ⟨ih.1.trans grow,?_⟩
      rintro ⟨a,b⟩ e
      rw [pair,← bank] at e
      rcases F.changeAt (a.val*c.n+b.val) with z|⟨_,u,hu,v,hv,he,eq⟩
      · rw [z,bank] at e
        exact ih.2 ((pair _ _ _ _).mpr e)
      obtain ⟨rfl,rfl⟩ := (distinct hv b.isLt).mp eq
      apply (candidate ok hn L k a b).mp
      unfold Eligible tested snapshot
      rw [frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel)]
      exact he
  refine ⟨⟨L.source,hs.2,?_,?_,?_⟩,(all_rows h A k).bits,?_⟩
  · intro v; rw [aux k 10 (by unfold Frozen; decide),L.colors]
  · intro a b; unfold Important; rw [aux k 19 (by unfold Frozen; decide)]; exact L.demands a b
  · intro a b; rw [bank,union_eq_right.mpr hs.1,pair]
  · intro a b; rw [aux k 1 (by unfold Frozen; decide)]; exact (initial_model ok L).original a b

theorem insert_eq {u v : ℕ} (ch : RecordsChoice c k u v) :
    supply c (k+1) = insert (⟨u,ch.first.row⟩,⟨v,ch.first.col⟩) (supply c k) := by
  ext ⟨a,b⟩
  rw [pair,ch.insert,mem_insert,pair]
  simp only [distinct ch.first.col b.isLt,Prod.mk.injEq,Fin.ext_iff]
  split <;> grind

theorem hold (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅) (k : ℕ)
    (stop : T.stopped (D c) (supply c k)) : supply c (k+1) = supply c k := by
  have A := all_rows (space c) (initial ok hn L) k
  have halt := (live_iff (physical ok hn L k) A (level ok hn L k)).mpr stop
  ext ⟨a,b⟩
  rw [pair,pair]
  by_cases r : ready c k
  · rw [(one_round (space c) k r (rows_safe (space c) A.toInputRows)).2 halt _ (by omega)]
  · have z : (ShortcutRAM.r 8).eval c (before c k) = 0 := by unfold ready at r;omega
    rw [at_pass,ite_eq_left z,bank]

theorem awake (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) ∅) (k : ℕ)
    (active : ¬ T.stopped (D c) (supply c k)) : ready c k := by
  have h := space c
  suffices register (states c k).1 8 = 1 by
    unfold ready before
    rw [reg_of h (by decide) ((get_other h (by decide) (by decide : 14 ≠ 8)).trans this)
      (h.fits (by omega))]
    decide
  induction k with
  | zero => exact (initial_active h).1
  | succ k ih =>
    have prev : ¬T.stopped (D c) (supply c k) := by
      intro st; exact active ((hold ok hn L k st).symm ▸ st)
    have A := all_rows h (initial ok hn L) k
    have live' : live c (snapshot c k) := by
      by_contra halt
      exact prev ((live_iff (physical ok hn L k) A (level ok hn L k)).mp halt)
    have e : register (tested c k) 8 = 1 :=
      (stopped h (rows_safe h A.toInputRows).1).2.2.2.2.trans (ite_eq_left live')
    have er : register (before c k) 8 = 1 :=
      (get_other h (by decide : 14 ≤ 64) (by decide)).trans (ih prev)
    rw [at_pass,reg_of h (by decide) er (h.fits (by omega)),
      reg_of h (by decide) e (h.fits (by omega)),ite_eq_right (by decide : ¬1=0),
      ite_eq_right (by decide : ¬1=0),reg_fixed h _ _ (by decide +kernel),e]

end ShortcutRAM.Pre
