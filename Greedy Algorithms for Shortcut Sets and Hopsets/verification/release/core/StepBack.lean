import Debit
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

def Same (m t : Mem) := ∀ b, b=5 ∨ b=6 ∨ b=8 ∨ b=9 → ∀ j, rd t b j = rd m b j

theorem Same.reg (h : Same m t) (c : Config) (a v : ℕ) : Same m (setReg c t a v) := by
  intro b e j
  exact (read_other (by rcases e with rfl|rfl|rfl|rfl <;> decide : 0%256≠b%256)).trans (h b e j)

theorem Same.fixed (h : Same m t) (c : Config) (p : Cmd)
    (safe : ∀ b, b=5 ∨ b=6 ∨ b=8 ∨ b=9 → avoids b p = true) : Same m (act c p t) :=
  fun b e j => (frame _ _ _ (safe b e) _).trans (h b e j)

theorem unchanged_reg (c : Config) (t : Mem) (a v : ℕ) :
    A c (setReg c t a v) = A c t :=
  funext fun _ => funext fun _ => read_other (by decide : 0%256 ≠ 7%256)

variable {s : Node c → ℕ}
structure Back (f : Flow (graph c) k i) (m t : Mem) (s : Node c → ℕ) (y : Node c) : Prop where
  same : Same m t
  cur : register t 7 = loc y
  bal : Balance c i t y
  bound : ∀ a b, A c t a b ≤ capacity (graph c) k a b
  changed : ∀ a b, A c t a b ≠ f.amount a b → s y ≤ s a ∧ s y ≤ s b ∧
    Flow.reducedCost (fun j => D c m j) a b = 0

theorem Back.reg (p : Back f m t s y) (a : ℕ) : Back f m (setReg c t 4 a) s y := by
  refine ⟨p.same.reg c _ _,(get_other (space c) (by decide) (by decide)).trans p.cur,?_,?_,?_⟩
  · unfold Balance;rw [unchanged_reg];exact p.bal
  · rw [unchanged_reg];exact p.bound
  rw [unchanged_reg];exact p.changed

theorem retreat_exact (hn : 8 ≤ c.n) (hk : k ≤ c.n) (ac : Acyclic (graph c))
    (tree : Tree f m s) (p : Back f m t s y) (ne : y≠.source)
    (pre : predAt c m y = loc x) (lt : s x < s y) (e : f.residual x y) :
    register (act c retreat t) 7 = loc x ∧
    ((Inc c t (act c retreat t) x y ∧ f.amount x y < capacity (graph c) k x y) ∨
    (Inc c (act c retreat t) t y x ∧ 0 < f.amount y x)) := by
  have h := space c
  have nz : loc y ≠ 0 := fun e => ne (loc_inj e)
  have ey := reg_of h (by decide) p.cur (h.fits (loc_fits c y))
  have ep : (atWord 9 (r 7)).eval c t = loc x := by
    rw [E.eval,ey,p.same _ (by decide),show rd m 9 (loc y) = _ from pre,h.fits (loc_fits c x)]
  let w := setReg c t 8 (loc x)
  have ex : register w 8 = loc x := set_get h (by decide) (loc_fits c x)
  have wy : register w 7 = loc y := (get_other h (by decide) (by decide)).trans p.cur
  have cap5 := fun a b => ((p.same.reg c 8 (loc x)) 5 (by decide) _).trans (tree.caps a b)
  have clean : A c t x y = f.amount x y := by by_contra bad;exact lt.not_ge (p.changed _ _ bad).1
  have clean' : A c t y x = f.amount y x := by by_contra bad;exact lt.not_ge (p.changed _ _ bad).2.1
  have move := edits_exact hn hk ac ex wy cap5 e
    (by unfold w;rw [unchanged_reg,clean]) (by unfold w;rw [unchanged_reg,clean'])
  have still := reg_of h (by decide) ((reg_fixed h edits w (by decide)).trans ex) (h.fits (loc_fits c x))
  rw [retreat,guard_act,ey,ite_eq_right nz,seq_act,seq_act,put_act h (by decide),put_act h (by decide),ep,still]
  refine ⟨set_get h (by decide) (loc_fits c x),?_⟩
  unfold Inc at move ⊢
  simp only [w,unchanged_reg] at move ⊢
  exact move
end ShortcutRAM.Dense
