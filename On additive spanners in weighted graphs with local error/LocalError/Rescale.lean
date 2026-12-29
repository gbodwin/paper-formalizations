import LocalError.PrimMinimum
namespace LocalError.Lamp
open SimpleGraph Finset Network
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} {H K T : Finset (Sym2 V)}
    {s i j t : V} {C β g α W : ℝ} {L : ℕ}

omit [DecidableEq V] in
theorem scale_volume (N : Network V) (H : Finset (Sym2 V)) (μ : V → ℝ) (L : ℕ) (α W : ℝ) :
    N.volume H μ L (2*α) W = N.volume H μ L 2 (α*W) := by
  have h (a x : V) : N.levels H L (2*α) W a x = N.levels H L 2 (α*W) a x := by
    ext i
    simp only [levels,mem_filter,mul_assoc]
  simp only [volume,h]

omit [DecidableEq V] in
theorem scale_gain {μ : V → ℝ} (inc : H ⊆ K) (hμ : ∀ x, 0 ≤ μ x)
    (ha : 0 ≤ α) (hw : 0 ≤ W) (hb : β ≤ 1) (ha' : α ≤ 1)
    (hL : 8 ≤ L*(2*α) ∨ (β = 0 ∧ L = 4))
    (X : Finset V) (h : ∀ x ∈ X, ∃ A : Finset V, C ≤ ∑ a ∈ A, μ a ∧
      ∀ a ∈ A, N.Close K a x (2*(β*W + α*W)) ∧ N.Drop H K a x (2*α*W/2)) :
    N.volume H μ L (2*α) W + (∑ x ∈ X, μ x)*C ≤ N.volume K μ L (2*α) W := by
  rcases hL with hl|⟨rfl,rfl⟩
  · apply volume_gain inc hμ (by positivity) hw hl
    intro x hx
    obtain ⟨A,hA,hs⟩ := h x hx
    have hh : 2*(β*W + α*W) ≤ 4*W := by
      linarith [mul_le_of_le_one_left hw hb,mul_le_of_le_one_left hw ha']
    exact ⟨A,hA,fun a h => ⟨fun p => ((hs a h).1 p).weaken (add_le_add le_rfl hh),(hs a h).2⟩⟩
  rw [scale_volume,scale_volume N K]
  apply volume_gain inc hμ (by norm_num) (mul_nonneg ha hw) (by norm_num)
  intro x hx
  obtain ⟨A,hA,hs⟩ := h x hx
  have hh : 2*((0:ℝ)*W + α*W) ≤ 4*(α*W) := by linarith [mul_nonneg ha hw]
  rw [← mul_assoc (2:ℝ) α W]
  exact ⟨A,hA,fun a h => ⟨fun p => ((hs a h).1 p).weaken (add_le_add le_rfl hh),(hs a h).2⟩⟩
theorem sharper (ht : N.Connected T) (inc : T ⊆ H)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hb : β ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α) ∨ (β = 0 ∧ L = 4))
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
    apply scale_gain sub hμ ha hw0 hb ha' hL
    intro x hmem
    obtain ⟨u,f,q,eq,hnear⟩ := hx x hmem
    subst p
    have both (a) (h1 : a ∈ A) (b) (h2 : b ∈ B) :
        (N.Close K a x (2*(β*W + α*W)) ∧ N.Drop H K a x (2*α*W/2)) ∨
        (N.Close K b x (2*(β*W + α*W)) ∧ N.Drop H K b x (2*α*W/2)) := by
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
      rcases hd with h | h
      · exact Or.inl ⟨h3,h⟩
      · exact Or.inr ⟨h4,h⟩
    by_cases h : ∀ a ∈ A, N.Close K a x (2*(β*W + α*W)) ∧ N.Drop H K a x (2*α*W/2)
    · exact ⟨A,hA,h⟩
    obtain ⟨a,ha,hna⟩ := not_forall.mp h |>.imp fun _ => not_imp.mp
    exact ⟨B,hB,fun b h2 => (both a ha b h2).resolve_left hna⟩
  linarith [mul_le_mul_of_nonneg_right hX hC]

end LocalError.Lamp
