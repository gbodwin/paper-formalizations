import LocalError.Graph

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t x y a b i j : V}
  {H K : Finset (Sym2 V)} {A X δ : ℝ}

/-- A finite new route, with no old route even at the enlarged budget.
This includes a previously disconnected pair. -/
def Drop (N : Network V) (H K : Finset (Sym2 V)) (a x : V) (δ : ℝ) : Prop :=
  ∃ r, N.Route K a x r ∧ ¬N.Route H a x (r+δ)

def Close (N : Network V) (K : Finset (Sym2 V)) (a x : V) (r : ℝ) : Prop :=
  ∀ p : N.G.Walk a x, N.Route K a x (N.cost p + r)

/-- Input to the completion argument. The old graph has the outer
segments of a shortest walk. The new graph contains its middle too. -/
structure Stage (N : Network V) (H K : Finset (Sym2 V)) (s i y j t a x b : V)
    (A X : ℝ) where
  l : N.G.Walk s i
  p : N.G.Walk i y
  q : N.G.Walk y j
  r : N.G.Walk j t
  short : N.Short (l.append (p.append (q.append r)))
  left : Uses H l
  right : Uses H r
  midL : Uses K p
  midR : Uses K q
  inc : H ⊆ K
  first : N.Route H i a A
  last : N.Route H j b A
  middle : N.Route H y x X

namespace Stage
variable (S : N.Stage H K s i y j t a x b A X)
def length : ℝ := N.cost S.l + N.cost S.p + N.cost S.q + N.cost S.r

theorem improve (bad : ¬N.Route H s t (S.length + (4*A+2*X+2*δ))) :
    N.Close K a x (2*(A+X)) ∧ N.Close K b x (2*(A+X)) ∧
    (N.Drop H K a x δ ∨ N.Drop H K b x δ) := by
  have hp : N.Route K i y (N.cost S.p) := ⟨_,S.midL,le_rfl⟩
  have hq : N.Route K y j (N.cost S.q) := ⟨_,S.midR,le_rfl⟩
  have first := ((S.first.mono S.inc).symm.trans hp).trans (S.middle.mono S.inc)
  have last := ((S.last.mono S.inc).symm.trans hq.symm).trans (S.middle.mono S.inc)
  refine ⟨?_,?_,?_⟩
  · intro w
    apply first.weaken
    obtain ⟨f,_,hf⟩ := S.first
    obtain ⟨m,_,hm⟩ := S.middle
    have h := S.short (S.l.append (f.append (w.append (m.reverse.append (S.q.append S.r)))))
    simp only [cost_append,cost_reverse] at h
    linarith
  · intro w
    apply last.weaken
    obtain ⟨f,_,hf⟩ := S.last
    obtain ⟨m,_,hm⟩ := S.middle
    have h := S.short (S.l.append (S.p.append (m.append (w.reverse.append (f.reverse.append S.r)))))
    simp only [cost_append,cost_reverse] at h
    linarith
  · by_cases ha : N.Route H a x (A + N.cost S.p + X + δ)
    · refine Or.inr ⟨_,last,?_⟩
      intro hb
      have hl : N.Route H s i (N.cost S.l) := ⟨_,S.left,le_rfl⟩
      have hr : N.Route H j t (N.cost S.r) := ⟨_,S.right,le_rfl⟩
      apply bad
      apply (((((hl.trans S.first).trans ha).trans hb.symm).trans S.last.symm).trans hr).weaken
      unfold length
      linarith
    · exact Or.inl ⟨_,first,ha⟩

variable {W ε : ℝ}

theorem lemma2 (U : N.Stage H K s i y j t i x j 0 W)
    (bad : ¬N.Route H s t (U.length + (2+ε)*W)) :
    N.Close K i x (2*W) ∧ N.Close K j x (2*W) ∧
    (N.Drop H K i x (ε*W/2) ∨ N.Drop H K j x (ε*W/2)) := by
  simpa using U.improve (δ := ε*W/2) (fun h => bad (h.weaken (by linarith)))

theorem lemma3 (U : N.Stage H K s i y j t a x b W W)
    (bad : ¬N.Route H s t (U.length + (6+ε)*W)) :
    N.Close K a x (4*W) ∧ N.Close K b x (4*W) ∧
    (N.Drop H K a x (ε*W/2) ∨ N.Drop H K b x (ε*W/2)) := by
  have h := U.improve (δ := ε*W/2) (fun h => bad (h.weaken (by linarith)))
  rwa [show 2*(W+W) = 4*W by linarith] at h

theorem lemma11 (U : N.Stage H K s s y t t s x t 0 (ε*W/4))
    (bad : ¬N.Route H s t (U.length + ε*W)) :
    N.Close K s x (ε*W/2) ∧ N.Close K t x (ε*W/2) ∧
    (N.Drop H K s x (ε*W/4) ∨ N.Drop H K t x (ε*W/4)) := by
  have h := U.improve (δ := ε*W/4) (fun h => bad (h.weaken (by linarith)))
  rwa [show 2*(0+ε*W/4) = ε*W/2 by linarith] at h

theorem lemma12 (U : N.Stage H K s s y t t a x b W (ε*W/4))
    (he : 0 ≤ ε) (hw : 0 ≤ W)
    (bad : ¬N.Route H s t (U.length + (4+ε)*W)) :
    N.Close K a x ((2+ε)*W) ∧ N.Close K b x ((2+ε)*W) ∧
    (N.Drop H K a x (ε*W/4) ∨ N.Drop H K b x (ε*W/4)) := by
  obtain ⟨ha,hb,hd⟩ := U.improve (δ := ε*W/4) (fun h => bad (h.weaken (by linarith)))
  have h := mul_nonneg he hw
  exact ⟨fun p => (ha p).weaken (by linarith),fun p => (hb p).weaken (by linarith),hd⟩

end Stage
end LocalError.Network
