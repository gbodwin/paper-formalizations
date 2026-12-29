import LocalError.Rich

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {H K T : Finset (Sym2 V)}
    {s i j t : V} {C β g α W : ℝ} {L : ℕ}

theorem massCharge (ht : N.Connected T) (inc : T ⊆ H)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hb : β ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α))
    (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hs : N.Short (l.append (p.append r)))
    (hl : Uses H l) (hp : Uses K p) (hr : Uses H r) (sub : H ⊆ K)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) (hw0 : 0 ≤ W) (hwT : W ≤ N.weight T)
    (A B : Finset V) (hA : C ≤ ∑ a ∈ A, N.mass T g a) (hB : C ≤ ∑ b ∈ B, N.mass T g b)
    (first : ∀ a ∈ A, N.Route H i a (β*W)) (last : ∀ b ∈ B, N.Route H j b (β*W))
    (bad : ¬N.Route H s t (N.cost (l.append (p.append r)) + (4*β+4*α)*W)) :
    3*N.volume H (N.mass T g) L (2*α) W + α*C*N.cost p ≤
      3*N.volume K (N.mass T g) L (2*α) W := by
  obtain ⟨X,hX,hx⟩ := packMass ht hg ha ha' hw0 hwT p
    (Short.left p r (Short.right l _ hs)) hw
  have hμ (x : V) := hg.trans (N.mass_ge T g x)
  have hg' : N.volume H (N.mass T g) L (2*α) W + (∑ x ∈ X, N.mass T g x)*C ≤
      N.volume K (N.mass T g) L (2*α) W := by
    apply volume_gain sub hμ (by positivity) hw0 hL
    intro x hmem
    obtain ⟨u,f,q,eq,hnear⟩ := hx x hmem
    subst p
    have both (a) (h1 : a ∈ A) (b) (h2 : b ∈ B) :
        (N.Close K a x (4*W) ∧ N.Drop H K a x (2*α*W/2)) ∨
        (N.Close K b x (4*W) ∧ N.Drop H K b x (2*α*W/2)) := by
      let U : N.Stage H K s i u j t a x b (β*W) (α*W) :=
        { l := l, p := f, q := q, r := r
          short := by simpa only [Walk.append_assoc] using hs
          left := hl, right := hr, inc := sub
          midL := ((uses_append _ _).mp hp).1
          midR := ((uses_append _ _).mp hp).2
          first := first _ h1, last := last _ h2, middle := hnear.mono inc }
      have fail : ¬ N.Route H s t (U.length + (4*(β*W)+2*(α*W)+2*(2*α*W/2))) := by
        intro h
        apply bad
        apply h.weaken
        simp only [Stage.length,U,cost_append]
        linarith
      obtain ⟨h3,h4,hd⟩ := U.improve fail
      have hh : 2*(β*W + α*W) ≤ 4*W := by
        linarith [mul_le_of_le_one_left hw0 hb,mul_le_of_le_one_left hw0 ha']
      rcases hd with h | h
      · exact Or.inl ⟨fun w => (h3 w).weaken (add_le_add le_rfl hh),h⟩
      · exact Or.inr ⟨fun w => (h4 w).weaken (add_le_add le_rfl hh),h⟩
    by_cases h : ∀ a ∈ A, N.Close K a x (4*W) ∧ N.Drop H K a x (2*α*W/2)
    · exact ⟨A,hA,h⟩
    obtain ⟨a,ha,hna⟩ := not_forall.mp h |>.imp fun _ => not_imp.mp
    exact ⟨B,hB,fun b h2 => (both a ha b h2).resolve_left hna⟩
  linarith [mul_le_mul_of_nonneg_right hX hC]

end LocalError.Network
