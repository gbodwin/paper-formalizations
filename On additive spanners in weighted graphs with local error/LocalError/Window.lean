import LocalError.Bridge
import LocalError.Slice

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t i j a b : V}
  {H K : Finset (Sym2 V)} {d k : ℕ} {W : ℝ}

theorem endSet (L : N.Light d H) (l : N.G.Walk s i) (hl : N.Short l)
    (hw : ∀ e ∈ l.edges, N.w e ≤ W)
    (h : ∃ v, N.G.Adj i v ∧ s(i,v) ∉ H ∧ N.w s(i,v) ≤ W) :
    ∃ A : Finset V, d * (missing H l + 1) ≤ 12 * A.card ∧
      ∀ a ∈ A, N.Attached H l a W := by
  by_cases hz : missing H l = 0
  · obtain ⟨v,hv,he,hwv⟩ := h
    obtain ⟨A,hA,ha⟩ := L i v hv he
    refine ⟨A,by rw [hz,Nat.zero_add,Nat.mul_one]; omega,?_⟩
    intro x hx
    obtain ⟨h1,h2,h3⟩ := ha x hx
    exact ⟨i,l,.nil,by simp,h1,h2,h3.trans hwv⟩
  obtain ⟨A,hA,ha⟩ := attached_count L l hl hw
  refine ⟨A,?_,ha⟩
  calc
    _ ≤ d * (missing H l + missing H l) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [Nat.mul_add]; omega

omit [DecidableEq V] in
theorem uses_append (l : N.G.Walk s i) (r : N.G.Walk i t) :
    Uses H (l.append r) ↔ Uses H l ∧ Uses H r := by
  simp only [Uses,Walk.edges_append,List.mem_append]
  constructor
  · intro h
    exact ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩
  · exact fun h e he => he.elim (h.1 e) (h.2 e)

theorem detour (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hl : Uses K l) (hr : Uses K r) (inc : H ⊆ K)
    (ha : N.Attached H l a W) (hb : N.Attached H r b W)
    (hm : missing H (l.append (p.append r)) ≤ k) (hc : N.Bridges H K a b k) :
    N.Route K s t (N.cost (l.append (p.append r)) + 4*W) := by
  obtain ⟨u,f,g,rfl,au,eu,wu⟩ := ha
  obtain ⟨v,h,z,rfl,bv,ev,wv⟩ := hb
  have ma : N.Route K u a W := (step au (inc eu)).weaken wu
  have mb : N.Route K v b W := (step bv (inc ev)).weaken wv
  let mid := g.append (p.append h)
  have bound : missing H mid ≤ k := by
    simp only [missing_append] at hm
    unfold mid
    simp only [missing_append]
    omega
  have bridge : N.Route K a b (W + N.cost mid + W) := by
    apply (hc (.cons au.symm (mid.append (.cons bv .nil))) ?_).weaken
    · rw [cost_cons,Sym2.eq_swap (a := a),cost_append,cost_cons,cost_nil]
      linarith
    · simpa [missing,Sym2.eq_swap (a := a) (b := u),eu,ev] using bound
  apply (lemma8 f mid z ((uses_append _ _).mp hl).1 ((uses_append _ _).mp hr).2 ma mb bridge).weaken
  simp only [mid,cost_append]
  linarith

omit [DecidableEq V] in
theorem Attached.reverse {l : N.G.Walk s t} (h : N.Attached H l a W) :
    N.Attached H l.reverse a W := by
  obtain ⟨u,p,q,rfl,h1,h2,h3⟩ := h
  exact ⟨u,q.reverse,p.reverse,Walk.reverse_append _ _,h1,h2,h3⟩

omit [DecidableEq V] in
theorem Short.reverse {l : N.G.Walk s t} (h : N.Short l) : N.Short l.reverse := by
  intro r
  simpa using h r.reverse

theorem window (L : N.Light d H) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : ∀ e ∈ p.edges, N.w e ≤ W) (m : ℕ) (hm : 2*m < missing H p) :
    ∃ (F : Finset (Sym2 V)) (A B : Finset V),
      N.Valid F ∧ F.card ≤ 2*m ∧ d * (m+1) ≤ 12*A.card ∧ d * (m+1) ≤ 12*B.card ∧
      ∀ K, H ⊆ K → F ⊆ K → ∀ a ∈ A, ∀ b ∈ B,
        N.Bridges H K a b (missing H p) → N.Route K s t (N.cost p + 4*W) := by
  obtain ⟨u,l,q,hp,hl,f,hf,ef,wf⟩ := cut (H := H) p m (by omega)
  subst p
  rw [missing_append] at hm
  obtain ⟨v,r,g,hq,hr,z,hz,ez,wz⟩ := cut (H := H) q.reverse m (by rw [missing_reverse]; omega)
  have hsp := Short.left l q hs
  have hsq := Short.right l q hs
  have hsr := Short.left r g (hq ▸ hsq.reverse : N.Short (r.append g))
  have wq (e : Sym2 V) (he : e ∈ q.reverse.edges) : N.w e ≤ W := by
    apply hw
    simp only [Walk.edges_append,List.mem_append]
    exact Or.inr (by simpa using he)
  obtain ⟨A,hA,ha⟩ := endSet L l hsp (fun e he => hw e (by simp [he])) ⟨f,hf,ef,hw _ wf⟩
  obtain ⟨B,hB,hb⟩ := endSet L r hsr
    (fun e he => wq e (by rw [hq]; simp [he])) ⟨z,hz,ez,wq _ wz⟩
  rw [hl] at hA
  rw [hr] at hB
  refine ⟨buy H l ∪ buy H r.reverse,A,B,(buy_valid _).union (buy_valid _),?_,hA,hB,?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add (buy_card _) (buy_card _)).trans
    rw [hl,missing_reverse,hr]
    omega
  intro K inc hF a h1 b h2 hc
  have eq : q = g.reverse.append r.reverse := by
    simpa using congrArg Walk.reverse hq
  rw [eq] at hc ⊢
  exact detour l g.reverse r.reverse
    (buy_uses _ inc (subset_union_left.trans hF))
    (buy_uses _ inc (subset_union_right.trans hF)) inc (ha a h1) (hb b h2).reverse le_rfl hc

end LocalError.Network
