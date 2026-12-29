import Semantic
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

variable {s y u v t : Fin c.n}

theorem Model.reach (M : Model c T m H) {u v : Fin c.n} (e : DirectedPaths.augment T.G (T.base ∪ H) u v) :
    u ≠ v ∧ Reachable T.G u v := by
  rcases e with h|h
  · refine ⟨?_,reachable_edge h⟩
    rw [M.source] at h
    exact fun he => h.1 (congrArg Fin.val he)
  exact (mem_candidates _ _).mp (T.augmentation_legal M.legal h)

theorem Model.forward (M : Model c T m H) (hy : Reachable T.G s y)
    (p : DWalk y t) (hp : Allowed (T.graph H s) p) : Route c m s.val y.val t.val (T.count p) := by
  rw [ChainTransitionCost.count_eq_entry_cost T M.legal p (T.allowed_rebase M.legal hy p hp)]
  suffices ∀ (a b : Fin c.n) (q : DWalk a b), Allowed (T.graph H s) q →
      Reachable T.G s a → ∀ z, Route c m s.val y.val a.val z →
      Route c m s.val y.val b.val (z+walkCost (ChainTransitionCost.charge (label T.chains)) q) by
    apply this _ _ p hp hy
    rw [← (M.cost y y).1]; exact .atStart
  intro a b q
  induction q with
  | nil => intro _ _ _ hr; simpa using hr
  | @cons a w b e q ih =>
    intro hq ha z hr
    obtain ⟨he,hh⟩ := (allowed_cons _ _ _).mp hq
    rw [walkCost_cons,← Nat.add_assoc,← (M.cost a w).2.1]
    exact ih hh (reachable_trans ha (M.reach he.1).2) _
      (.next hr w.isLt ((M.arc s a w ha).mpr he))

theorem Model.reverse (M : Model c T m H) (hy : Reachable T.G s y)
    {z : ℕ} (hr : Route c m s.val y.val t.val z) :
    ∃ p : DWalk y t, Allowed (T.graph H s) p ∧ T.count p = z := by
  suffices aux : ∀ (b z : ℕ) (r : Route c m s.val y.val b z),
      ∃ p : DWalk y (⟨b,r.end_lt y.isLt⟩ : Fin c.n), Allowed (T.graph H s) p ∧
        ChainTransitionCost.present (label T.chains y) +
          walkCost (ChainTransitionCost.charge (label T.chains)) p = z by
    obtain ⟨p,hp,h⟩ := aux _ _ hr
    exact ⟨p,hp,(ChainTransitionCost.count_eq_entry_cost T M.legal p
      (T.allowed_rebase M.legal hy p hp)).trans h⟩
  intro b z r
  induction r with
  | atStart => exact ⟨.nil,allowed_nil _ _,(M.cost y y).1.symm⟩
  | @next a b z prev hb e ih =>
    let u : Fin c.n := ⟨a,prev.end_lt y.isLt⟩
    let v : Fin c.n := ⟨b,hb⟩
    obtain ⟨p,hp,hcost⟩ := ih
    have hu : Reachable T.G s u := reachable_trans hy
      ((reachable_augment_iff _ _ (T.augmentation_legal M.legal) y u).mp
        ⟨p,allowed_mono (fun _ _ he => he.1) hp⟩)
    have he := (M.arc s u v hu).mp e
    have had : (⊤ : SimpleGraph (Fin c.n)).Adj u v := by simpa using (M.reach he.1).1
    let q : DWalk u v := .cons had .nil
    have hq : Allowed (T.graph H s) q := (allowed_cons _ _ _).mpr ⟨he,allowed_nil _ _⟩
    refine ⟨p.append q,(allowed_append _ _ _).mpr ⟨hp,hq⟩,?_⟩
    have hadd (w : Fin c.n → Fin c.n → ℕ) :
        walkCost w (p.append q) = walkCost w p + walkCost w q := by
      simp [walkCost,SimpleGraph.Walk.darts_append]
    rw [hadd,← Nat.add_assoc,hcost]
    exact congrArg (z+·) (by rw [show q = .cons had .nil from rfl,walkCost_cons,walkCost_nil,Nat.add_zero];
                              exact (M.cost u v).2.1.symm)

theorem Model.suffix (M : Model c T m H) (A : Initial c m (pos c)) (hy : Reachable T.G s y)
    (t : Fin c.n) :
    let d := read c (act c tabulate m) s.val y.val t.val
    (∃ p : DWalk y t, T.FixedRootSuffixMinimum H s p ∧ T.count p = d) ∨
    (d = c.n+1 ∧ ¬Reachable (T.graph H s) y t) := by
  have E := exact_price (space c) (A.topo _ s.isLt) s.isLt y.isLt t.isLt
  rcases E.2 with r|⟨d,no⟩
  · obtain ⟨p,hp,h⟩ := M.reverse hy r
    exact .inl ⟨p,⟨hp,fun q hq => h.trans_le (E.1 _ (M.forward hy q hq))⟩,h⟩
  · exact .inr ⟨d,fun ⟨p,hp⟩ => no _ (M.forward hy p hp)⟩

theorem Model.price (M : Model c T m H) (A : Initial c m (pos c)) (ht : Reachable T.G s t) :
    read c (act c tabulate m) s.val s.val t.val = T.distance H s t := by
  obtain ⟨p,hp,h⟩ := T.distance_spec H ht
  rcases M.suffix A (reachable_refl _ s) t with ⟨q,⟨hq,minimal⟩,eq⟩|⟨_,no⟩
  · exact le_antisymm (eq.symm.trans_le ((minimal p hp).trans_eq h))
      ((T.distance_le_walk _ ht q hq).trans_eq eq)
  exact (no ⟨p,hp⟩).elim
end ShortcutRAM.Pre
