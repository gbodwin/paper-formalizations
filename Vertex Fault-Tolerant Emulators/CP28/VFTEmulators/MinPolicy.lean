import VFTEmulators.MinDistance
namespace VFTEmulators.Online.Min
open Finset Node Job
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {c : Tape m d} {r : Job m} {F : Finset (Node m)} {i : Fin m}

abbrev demand (c : Tape m d) (r : Job m) (F : Finset (Node m)) :=
  forces (G m) (H c r) unitW 2 5 (ends r).1 (ends r).2 F

abbrev price (c : Tape m d) (r : Job m) (F : Finset (Node m)) :=
  cost (G m) (H c r) unitW F

theorem step (c : Tape m d) (r : Job m) (F : Finset (Node m)) (j : Job m)
    (tk : take c j) (lt : time j < time r) (hx : (ends j).1 ∉ F) (hy : (ends j).2 ∉ F) :
    price c r F (ends j).1 (ends j).2 ≤ 1 ∧ price c r F (ends j).2 (ends j).1 ≤ 1 := by
  have ne := (well m).2.2 j
  have g : Adj (G m) (ends j).1 (ends j).2 := ⟨ne,input_mem j⟩
  have h : Adj (H c r) (ends j).1 (ends j).2 := ⟨ne,earlier c tk lt⟩
  exact ⟨(edge _ hx hy h).trans (edge unitW hx hy g),
    (edge _ hy hx h.rev).trans (edge unitW hy hx g.rev)⟩

theorem two {x : Node m} (bad : demand c r F)
    (l : price c r F (ends r).1 x ≤ 1) (k : price c r F x (ends r).2 ≤ 1) : False := by
  apply bad.2.2.2.not_ge
  exact (tri _ _ _ _ x _).trans ((add_le_add l k).trans (by norm_num [unitW]))

theorem three_step {x y : Node m} (bad : demand c r F)
    (l : price c r F (ends r).1 x ≤ 1) (k : price c r F x y ≤ 1)
    (s : price c r F y (ends r).2 ≤ 1) : False := by
  apply bad.2.2.2.not_ge
  exact (tri _ _ _ _ x _).trans ((add_le_add l
    ((tri _ _ _ x y _).trans (add_le_add k s))).trans (by norm_num [unitW]))

theorem brace_req (bad : demand c brace F) : a ∈ F := by
  by_contra ha
  exact two (x := a) bad
    (step c brace F bridge trivial (by simp [time]) ha bad.2.1).2
    (step c brace F anchor trivial (by simp [time]) bad.2.2.1 ha).2

theorem twig_req (bad : demand c (twig i) F) : F.Nonempty := by
  by_contra h
  have ha : a ∉ F := fun hm => h ⟨_,hm⟩
  have hu : u ∉ F := fun hm => h ⟨_,hm⟩
  exact three_step (x := a) (y := u) bad
    (step c (twig i) F (root i) trivial (by simp [time]) bad.2.1 ha).1
    (step c (twig i) F anchor trivial (by simp [time]; omega) hu ha).2
    (step c (twig i) F trunk trivial (by simp [time]; omega) bad.2.2.1 hu).2

theorem spoke_req (bad : demand c (spoke i) F) : F = {a,z} := by
  have ha : a ∈ F := by
    by_contra h
    exact two (x := a) bad
      (step c (spoke i) F (root i) trivial (by simp [time]) bad.2.1 h).1
      (step c (spoke i) F anchor trivial (by simp [time]; omega) bad.2.2.1 h).2
  have hz : z ∈ F := by
    by_contra h
    exact two (x := z) bad
      (step c (spoke i) F (twig i) trivial (by simp [time]; omega) bad.2.1 h).1
      (step c (spoke i) F trunk trivial (by simp [time]; omega) h bad.2.2.1).1
  exact (eq_of_subset_of_card_le (show ({a,z} : Finset _) ⊆ F by
    intro x hx; simp at hx; grind) (by simpa using bad.1)).symm

theorem test_req (bad : demand c test F) : b ∈ F ∨ t ∈ F := by
  by_contra! h
  exact three_step (x := b) (y := t) bad
    (step c test F brace trivial (by simp [time]; omega) h.1 bad.2.1).2
    (step c test F stem trivial (by simp [time]; omega) h.1 h.2).1
    (step c test F lastLeg trivial (by simp [time]; omega) bad.2.2.1 h.2).2

/-- Minimize cardinality. For equal cardinality put {a} first, {b} second.
No other tie between different minimizers occurs on a taken job here. -/
def first (P F : Finset (Node m)) :=
  P.card ≤ F.card ∧ (P.card = F.card → P = F ∨ P = {a} ∨ (P = {b} ∧ F ≠ {a}))

theorem first_forcing (bad : demand c r F) : first (prefer r) F := by
  by_cases empty : prefer r = ∅
  · simp [first,empty]
    exact fun h => (card_eq_zero.mp h.symm).symm
  cases r <;> simp [prefer] at empty
  · have h : 1 ≤ F.card := card_pos.mpr ⟨_,brace_req bad⟩
    simp [first,prefer,h]
  · have h : 1 ≤ F.card := card_pos.mpr (twig_req bad)
    simp [first,prefer,h]
  · rw [spoke_req bad]
    simp [first,prefer]
  · have h := test_req bad
    have pos : 1 ≤ F.card := card_pos.mpr (by rcases h with h|h <;> exact ⟨_,h⟩)
    have ne : F ≠ {a} := by intro eq; simp [eq] at h
    simp [first,prefer,pos,ne]

end
end VFTEmulators.Online.Min
