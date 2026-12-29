import Links
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd Cache
variable {c : Config} {k : ℕ} {m : Mem}

theorem present_cap (x y : Node c) (h : ChainCoverFlow.edge (graph c) x y) :
    allocated c 5 x y := by
  cases x with
  | sink => cases y <;> contradiction
  | source =>
    cases y with
    | source => contradiction
    | sink => exact Or.inl ⟨rfl,rfl,rfl⟩
    | part w b =>
      cases b <;> try contradiction
      exact Or.inr ⟨w,Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  | part v a =>
    right; refine ⟨v,?_⟩
    cases y with
    | source => cases a <;> contradiction
    | sink =>
      cases a <;> try contradiction
      simp [fields,cells,plus,hit,Vertex.exit]
    | part w b =>
      cases a <;> cases b <;> try contradiction
      all_goals try (change v = w at h; subst w)
      all_goals first
        | exact Or.inr ⟨w,h.2,rfl,rfl,rfl⟩
        | simp [fields,cells,plus,hit,Vertex.entry,Vertex.exit,Vertex.mark,Vertex.bypass]

theorem present_reward (x y : Node c) (h : markInput x y) : allocated c 6 x y := by
  obtain ⟨v,rfl,rfl⟩ := h
  right;refine ⟨v,Or.inl ?_⟩
  simp [cells,plus,hit]

theorem nonzero_alloc (b : ℕ) (hb : b=5 ∨ b=6) (x y : Node c) (ne : target c k b x y ≠ 0) :
    allocated c b x y := by
  rcases hb with rfl|rfl
  · apply present_cap
    by_contra h
    exact ne (by simp [target,capacity,h])
  · apply present_reward
    by_contra h
    exact ne (by simp [target,h])

def beforeNet (c : Config) := act c prepare (raw c)
def net (c : Config) := act c splitNetwork (beforeNet c)

theorem correct_input (ok : Valid c) : Fixed c (slots c) (beforeNet c) := by
  have h := space c
  constructor
  · change register (beforeNet c) 1 = register (act c (prepare >>ₛ rest) (raw c)) 1
    rw [seq_act,reg_fixed h rest _ (by decide +kernel)]
    rfl
  intro v w
  rw [beforeNet,frame _ _ _ (by decide)]
  have le := input_bit h c.input.size (v.val*c.n+w.val)
  unfold raw
  rw [h.fits (by omega : rd (load c c.input.size).1 1 (v.val*c.n+w.val) ≤ _+4*c.n*c.n*c.n)]
  change _ ↔ G c v.val w.val
  unfold G
  rw [← loaded h ok v.isLt w.isLt _ (le_refl _)]
  omega

theorem zero_before (c : Config) (b : ℕ) (hb : b=5 ∨ b=6 ∨ b=7 ∨ b=13) (j : ℕ) :
    rd (beforeNet c) b j = 0 := by
  rw [beforeNet,frame _ _ _ (by rcases hb with rfl|rfl|rfl|rfl <;> decide)]
  suffices ∀ i, rd (load c i).1 b j = 0 from this _
  intro i
  induction i with
  | zero => simp [load,rd]
  | succ i ih =>
    simp only [load];split
    · exact ih
    rw [read_other (by rcases hb with rfl|rfl|rfl|rfl <;> decide : 1%256 ≠ b%256),ih]

theorem net_exact (ok : Valid c) (hn : 8 ≤ c.n) (b : ℕ) (hb : b=5 ∨ b=6) (x y : Node c) :
    rd (net c) b (addr c x y) = target c (slots c) b x y := by
  obtain ⟨bnd,forced⟩ := build_matrix hn (width_bound ok hn).2 (correct_input ok) b hb x y
  by_cases ne : target c (slots c) b x y = 0
  · rcases bnd with eq|eq
    · exact eq.trans ((zero_before c b (by omega) _).trans ne.symm)
    exact eq
  exact forced (nonzero_alloc b hb x y ne)
end ShortcutRAM.Dense
