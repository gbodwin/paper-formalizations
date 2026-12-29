import LocalError.Balls

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t x : V} {H T : Finset (Sym2 V)} {W r g α : ℝ}

def Beside (N : Network V) (H : Finset (Sym2 V)) {s t : V}
    (p : N.G.Walk s t) (x : V) (r : ℝ) :=
  ∃ (u : V) (a : N.G.Walk s u) (b : N.G.Walk u t),
    p = a.append b ∧ N.Route H u x r

theorem cross (p : N.G.Walk s t) (hw : ∀ e ∈ p.edges, N.w e ≤ W)
    (hr : 0 ≤ r) (h : r < N.cost p) :
    ∃ (u : V) (l : N.G.Walk s u) (q : N.G.Walk u t),
      p = l.append q ∧ q.length < p.length ∧ r < N.cost l ∧ N.cost l ≤ r+W := by
  induction p generalizing r with
  | nil => simp at h; exact (not_lt.mpr hr h).elim
  | @cons s v t a p ih =>
    rw [cost_cons] at h
    by_cases ha : r < N.w s(s,v)
    · refine ⟨v,.cons a .nil,p,rfl,by simp,by simpa using ha,?_⟩
      simp only [cost_cons,cost_nil,add_zero]
      exact (hw _ (by simp)).trans (le_add_of_nonneg_left hr)
    obtain ⟨u,l,q,hp,hl,hu,hq⟩ := ih (fun e he => hw e (by simp [he]))
      (show 0 ≤ r-N.w s(s,v) by linarith) (by linarith)
    exact ⟨u,.cons a l,q,by rw [hp,Walk.cons_append],by simp; omega,
      by rw [cost_cons]; linarith,by rw [cost_cons]; linarith⟩

variable [DecidableEq V] [Fintype V]

theorem packMass (ht : N.Connected T) (hg : 0 ≤ g)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hw0 : 0 ≤ W) (hwT : W ≤ N.weight T)
    (p : N.G.Walk s t) (hs : N.Short p) (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ X : Finset V, α*N.cost p ≤ 3*∑ x ∈ X, N.mass T g x ∧
      ∀ x ∈ X, N.Beside T p x (α*W) := by
  have hbound := (mul_le_of_le_one_left hw0 ha').trans hwT
  have haux : ∀ k : ℕ, ∀ s : V, ∀ p : N.G.Walk s t, p.length ≤ k → N.Short p →
      (∀ e ∈ p.edges, N.w e ≤ W) →
      ∃ X : Finset V, α*N.cost p ≤ 3*∑ x ∈ X, N.mass T g x ∧
        ∀ x ∈ X, N.Beside T p x (α*W) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro y q hlen hsq hwq
      let B := N.ball T y (α*W)
      have hB := ball_mass ht hg hbound y
      have hnear (x) (hx : x ∈ B) : N.Beside T q x (α*W) :=
        ⟨y,.nil,q,rfl,mem_ball.mp hx⟩
      by_cases hq : N.cost q ≤ 3*W
      · refine ⟨B,?_,hnear⟩
        unfold B
        linarith [mul_le_mul_of_nonneg_left hq ha]
      have hle := mul_le_of_le_one_left hw0 ha'
      obtain ⟨u,l,b,eq,bl,lo,hi⟩ := cross q hwq (show 0 ≤ 2*(α*W) by positivity) (by linarith)
      subst q
      obtain ⟨X,hX,h⟩ := ih b.length (bl.trans_le hlen) u b le_rfl
        (Short.right l b hsq) (fun e he => hwq e (by simp [he]))
      have dis : Disjoint B X := by
        refine disjoint_left.mpr ?_
        intro x hx hx'
        obtain ⟨v,f,c,eq,hv⟩ := h x hx'
        subst b
        obtain ⟨j,_,hj⟩ := (mem_ball.mp hx).trans hv.symm
        have hc := hsq (j.append c)
        simp only [cost_append] at hc
        linarith [cost_nonneg f]
      refine ⟨B ∪ X,?_,?_⟩
      · rw [sum_union dis,cost_append]
        have hu := mul_le_mul_of_nonneg_left (show N.cost l ≤ 3*W by linarith) ha
        unfold B
        linarith
      intro x hx
      rcases mem_union.mp hx with hb | hx'
      · exact hnear _ hb
      obtain ⟨v,f,c,eq,hv⟩ := h x hx'
      exact ⟨v,l.append f,c,by rw [eq,Walk.append_assoc],hv⟩
  exact haux p.length s p le_rfl hs hw

end LocalError.Network
