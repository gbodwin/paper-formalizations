import StepBack
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow CanonicalSegments DirectedPaths FiniteDifferenceConstraints Pre Cache E Cmd
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {k i : ℕ} {f : Flow (graph c) k i} {m t u : Mem} {x y : Node c}

variable {s : Node c → ℕ}

theorem Back.step (p : Back f m t s y) (hn : 8 ≤ c.n) (hk : k ≤ c.n) (ac : Acyclic (graph c))
    (tree : Tree f m s) (ne : y ≠ .source) :
    ∃ x, s x < s y ∧ Back f m (act c retreat t) s x := by
  obtain ⟨x,pre,lt,e,tight⟩ := tree.back y ne
  obtain ⟨reg,edit⟩ := retreat_exact hn hk ac tree p ne pre lt e
  have same := p.same.fixed c retreat (by intro b hb;rcases hb with rfl|rfl|rfl|rfl <;> decide)
  have old (a b : Node c) (eq : A c (act c retreat t) a b = A c t a b)
      (h : A c (act c retreat t) a b ≠ f.amount a b) :
      s x ≤ s a ∧ s x ≤ s b ∧ Flow.reducedCost (fun j => D c m j) a b = 0 := by
    rw [eq] at h
    obtain ⟨u,v,w⟩ := p.changed a b h
    exact ⟨lt.le.trans u,lt.le.trans v,w⟩
  refine ⟨x,lt,?_⟩
  unfold W at tight
  rcases edit with ⟨inc,e⟩|⟨inc,e⟩
  · rw [Flow.residualPrice_forward ac (of_room f e)] at tight
    refine ⟨same,reg,inc.bal.mp p.bal,fun a b => ?_,fun a b h => ?_⟩
    · rw [inc a b]
      split
      · rename_i he;obtain ⟨rfl,rfl⟩ := he
        have clean : A c t a b = f.amount a b := by
          by_contra bad;exact lt.not_ge (p.changed a b bad).1
        omega
      simpa using p.bound a b
    by_cases he : a=x ∧ b=y
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨le_rfl,lt.le,by simp only [Flow.reducedCost];omega⟩
    exact old a b (by rw [inc a b,ite_eq_right he,add_zero]) h
  rw [Flow.residualPrice_backward ac (f.edge_of_positive e)] at tight
  refine ⟨same,reg,inc.bal.mpr p.bal,fun a b => ?_,fun a b h => ?_⟩
  · have := p.bound a b;rw [inc a b] at this;omega
  by_cases he : a=y ∧ b=x
  · obtain ⟨rfl,rfl⟩ := he
    exact ⟨lt.le,le_rfl,by simp only [Flow.reducedCost];omega⟩
  exact old a b (by rw [inc a b,ite_eq_right he,add_zero]) h

theorem back_all (hn : 8 ≤ c.n) (hk : k ≤ c.n) (ac : Acyclic (graph c))
    (tree : Tree f m s) : Back f m (act c rewind m) s .source := by
  let I := fun j t => ∃ y, Back f m t s y ∧ (y=.source ∨ s y+j < dim c)
  suffices I (dim c) (act c rewind m) by
    obtain ⟨y,p,e⟩ := this
    rcases e with rfl|bad
    · exact p
    omega
  have h := space c
  rw [rewind,seq_act,put_act h (by decide),show (1:E).eval c m = 1 from rfl]
  apply dim_loop 4 (fun _ => retreat) I
  · have same : Same m m := fun _ _ _ => rfl
    refine ⟨.sink,⟨same.reg c 7 1,set_get h (by decide) (loc_fits c .sink),?_,?_,?_⟩,.inr (tree.low _)⟩
    · intro j
      rw [unchanged_reg,tree.val]
      have := f.balance j
      by_cases eq : j=.sink
      · simp only [eq,ite_true,reduceCtorEq,ite_false,add_zero] at this ⊢
        rw [← this,Nat.add_assoc]
      simp only [ite_eq_right eq,add_zero] at this ⊢
      exact this
    · rw [unchanged_reg,tree.val];exact f.bounded
    rw [unchanged_reg,tree.val];simp
  rintro j _ t ⟨y,b,e⟩
  have p := b.reg j
  by_cases ne : y=.source
  · subst y
    have go := reg_of h (by decide) p.cur (h.fits (loc_fits c .source))
    rw [retreat,guard_act,go,ite_eq_left (show loc (.source : Node c) = 0 from rfl)]
    exact ⟨.source,p,.inl rfl⟩
  obtain ⟨x,l,w⟩ := p.step hn hk ac tree ne
  exact ⟨x,w,.inr (by have := e.resolve_left ne;omega)⟩
end ShortcutRAM.Dense
