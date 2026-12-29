import LocalError.Light
import LocalError.Trees

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t x y : V} {H : Finset (Sym2 V)} {W D : ℝ}

/-- A light edge into a shortest route, whose length is D. -/
def Near (N : Network V) (H : Finset (Sym2 V)) (s t x : V) (D W : ℝ) : Prop :=
  ∃ (y : V) (p : N.G.Walk s y) (q : N.G.Walk y t),
    N.cost p + N.cost q = D ∧ N.G.Adj y x ∧ s(y,x) ∈ H ∧ N.w s(y,x) ≤ W

theorem Near.hit (h : N.Near H s t x D W) {K : Finset (Sym2 V)} (k : N.Rooted K x) :
    N.Route K s t (D + 2*W) := by
  obtain ⟨y,p,q,hd,a,_,ha⟩ := h
  rw [← hd,← cost_append]
  exact lemma6 k p q a ha

def Attached (N : Network V) {s t : V} (H : Finset (Sym2 V))
    (r : N.G.Walk s t) (x : V) (W : ℝ) : Prop :=
  ∃ (y : V) (p : N.G.Walk s y) (q : N.G.Walk y t),
    r = p.append q ∧ N.G.Adj y x ∧ s(y,x) ∈ H ∧ N.w s(y,x) ≤ W

theorem Attached.near {r : N.G.Walk s t} (h : N.Attached H r x W) :
    N.Near H s t x (N.cost r) W := by
  obtain ⟨y,p,q,rfl,a,ha,hw⟩ := h
  exact ⟨y,p,q,(cost_append _ _).symm,a,ha,hw⟩

variable [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
private theorem fan (L : N.Light d H) (a : N.G.Adj y x) (ha : s(y,x) ∉ H)
    (p : N.G.Walk s y) (q : N.G.Walk y t) {T : ℝ}
    (r : N.G.Walk s t) (he : r = p.append q) (hw : N.w s(y,x) ≤ W)
    (hp : N.w s(y,x) ≤ N.cost p) (hq : N.w s(y,x) + T < N.cost q) :
    ∃ A : Finset V, d ≤ A.card ∧ ∀ v ∈ A, N.Attached H r v W ∧
      (∃ b : N.G.Walk v t, N.cost b ≤ N.cost r) ∧ (∃ b : N.G.Walk s v, N.cost b + T < N.cost r) := by
  have hd : N.cost r = N.cost p + N.cost q := by rw [he,cost_append]
  obtain ⟨A,hA,h⟩ := L y x a ha
  refine ⟨A,hA,?_⟩
  intro v hv
  obtain ⟨av,ev,wv⟩ := h v hv
  refine ⟨⟨y,p,q,he,av,ev,wv.trans hw⟩,⟨.cons av.symm q,?_⟩,⟨p.append (.cons av .nil),?_⟩⟩
  · rw [cost_cons,Sym2.eq_swap (a := v)]
    linarith
  · rw [cost_append,cost_cons,cost_nil]
    linarith

/-- Group missing edges in threes. The inner endpoint of the lighter of
the first two edges has its entire fan inside the block in the distance
coordinate. The third edge ensures strict separation from later blocks. -/
private theorem block (L : N.Light d H) (p : N.G.Walk s t) (hm : 3 ≤ missing H p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ (u : V) (l : N.G.Walk s u) (r : N.G.Walk u t), p = l.append r ∧
      missing H p = missing H r + 3 ∧
      ∃ A : Finset V, d ≤ A.card ∧ ∀ v ∈ A, N.Attached H p v W ∧
      (∃ b : N.G.Walk v t, N.cost b ≤ N.cost p) ∧
      (∃ b : N.G.Walk s v, N.cost b + N.cost r < N.cost p) := by
  obtain ⟨i,j,a,l,p₁,he,ha,h₁⟩ := split_missing (H := H) p (by omega)
  obtain ⟨k,m,b,q,p₂,hf,hb,h₂⟩ := split_missing (H := H) p₁ (by omega)
  obtain ⟨u,v,c,z,r,hg,_,h₃⟩ := split_missing (H := H) p₂ (by omega)
  refine ⟨v,l.append (.cons a (q.append (.cons b (z.append (.cons c .nil))))),r,
    by simp [he,hf,hg,← Walk.append_assoc,Walk.cons_append],by omega,?_⟩
  have hwa := hw s(i,j) (by simp [he])
  have hwb := hw s(k,m) (by simp [he,hf])
  have hl := cost_nonneg l
  have hq := cost_nonneg q
  have hz := cost_nonneg z
  have hc := N.pos s(u,v)
  rcases le_total (N.w s(i,j)) (N.w s(k,m)) with h | h
  · apply fan L a.symm (by rwa [Sym2.eq_swap]) (l.append (.cons a .nil)) p₁
    · simp [he,← Walk.append_assoc]
    · rwa [Sym2.eq_swap]
    · rw [Sym2.eq_swap]
      simp only [cost_append,cost_cons,cost_nil]
      linarith
    · rw [Sym2.eq_swap]
      simp only [hf,hg,cost_append,cost_cons]
      linarith
  · apply fan L b hb (l.append (.cons a q)) (.cons b p₂)
    · simp [he,hf,← Walk.append_assoc]
    · exact hwb
    · simp only [cost_append,cost_cons]
      linarith
    · simp only [hg,cost_append,cost_cons]
      linarith

private theorem pack (L : N.Light d H) (k : ℕ) (p : N.G.Walk s t) (hs : N.Short p)
    (hm : 3*k ≤ missing H p) (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ A : Finset V, d*k ≤ A.card ∧ ∀ v ∈ A, N.Attached H p v W ∧
      ∃ b : N.G.Walk v t, N.cost b ≤ N.cost p := by
  induction k generalizing s with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,l,r,hp,hr,A,hA,h⟩ := block L p (by omega) hw
    subst p
    obtain ⟨B,hB,g⟩ := ih r (Short.right l r hs) (by omega)
      (fun e he => hw e (by simp [he]))
    have hd : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro v ha hb
      obtain ⟨a,wa⟩ := (h v ha).2.2
      obtain ⟨b,wb⟩ := (g v hb).2
      have hc := hs (a.append b)
      rw [cost_append a b] at hc
      linarith
    refine ⟨A ∪ B,by rw [card_union_of_disjoint hd,Nat.mul_succ]; omega,?_⟩
    intro v hv
    rcases mem_union.mp hv with ha | hb
    · exact ⟨(h v ha).1,(h v ha).2.1⟩
    obtain ⟨⟨y,f,j,hj,ay,ey,wy⟩,b,wb⟩ := g v hb
    refine ⟨⟨y,l.append f,j,?_,ay,ey,wy⟩,b,?_⟩
    · rw [hj,Walk.append_assoc]
    · rw [cost_append]
      exact wb.trans (le_add_of_nonneg_left (cost_nonneg _))

theorem attached_count (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ A : Finset V, d * missing H p ≤ 6 * A.card ∧
      ∀ v ∈ A, N.Attached H p v W := by
  by_cases hm : 3 ≤ missing H p
  · obtain ⟨A,hA,h⟩ := pack L (missing H p / 3) p hs (by omega) hw
    refine ⟨A,?_,fun v hv => (h v hv).1⟩
    calc
      _ ≤ d * (6 * (missing H p / 3)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (d * (missing H p / 3)) := by rw [Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hA
  by_cases h0 : 0 < missing H p
  · obtain ⟨u,v,a,l,r,he,ha,_⟩ := split_missing p h0
    obtain ⟨A,hA,h⟩ := L u v a ha
    refine ⟨A,Nat.mul_comm d _ ▸ ?_,?_⟩
    · exact Nat.mul_le_mul (by omega) hA
    intro x hx
    obtain ⟨b,hb,wb⟩ := h x hx
    exact ⟨u,l,.cons a r,he,b,hb,wb.trans (hw _ (by simp [he]))⟩
  · exact ⟨∅,by simp [show missing H p = 0 by omega],by simp⟩

theorem lemma1 (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) :
    ∃ A : Finset V, d * missing H p ≤ 6 * A.card ∧
      ∀ v ∈ A, N.Near H s t v (N.cost p) W := by
  obtain ⟨A,hA,h⟩ := attached_count L p hs hw
  exact ⟨A,hA,fun v hv => (h v hv).near⟩

end LocalError.Network
