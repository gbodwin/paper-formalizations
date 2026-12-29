import WeightedAdditive.All
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem Path.firstSplit (p : Path G F x y a i A Z) (hi : 0 < i) :
    ∃ u v b c L M U T, Path G F x u b 0 L U ∧ Path G F u y c i M T ∧
      a = b+c ∧ s(u,v) ∈ G.E ∧ s(u,v) ∉ F := by
  induction p with
  | nil => omega
  | @step u v _ _ k _ _ e q ih =>
    by_cases h : s(u,v) ∈ F
    · simp only [miss,h,↓reduceIte,zero_add] at hi ⊢
      obtain ⟨_,_,_,_,_,_,_,_,l,t,eq,he,ne⟩ := ih hi
      have head := Path.step e l
      simp only [miss,h,↓reduceIte,add_zero] at head
      exact ⟨_,_,_,_,_,_,_,_,head,t,by linarith,he,ne⟩
    exact ⟨_,_,_,_,_,_,_,_,.nil _,.step e q,by simp,e,h⟩

variable [Fintype V]

def Side (G : Graph V) (F L : Ed V) (x u : V) (b : ℝ) (j d : ℕ) :=
  ∃ N : Finset V, (j+1)*d ≤ 6*#N ∧ ∀ r ∈ N, ∃ t w, Can G (F ∪ L) x r t ∧
    Feasible G F r u j w ∧ t+w ≤ b+2*G.W

theorem side (hl : Light G F d) (p : Path G F x y a i A Z) (h : Tight G x y a)
    (hj : j < i) :
    ∃ u b c k L M U T, Path G F x u b j L U ∧ Path G F u y c k M T ∧
      a = b+c ∧ i = j+k ∧ Side G F L x u b j d := by
  obtain ⟨u,b,c,k,L,M,U,T,l,t,eq,ek,N,hN,adj⟩ :
      ∃ u b c k L M U T, Path G F x u b j L U ∧ Path G F u y c k M T ∧
        a = b+c ∧ i = j+k ∧ ∃ N : Finset V, (j+1)*d ≤ 6*#N ∧
        ∀ r ∈ N, ∃ v ∈ U, s(v,r) ∈ F := by
    by_cases h0 : j = 0
    · subst j
      obtain ⟨u,v,_,_,_,_,_,_,l,t,eq,e,ne⟩ := p.firstSplit hj
      obtain ⟨N,hN,hR⟩ := hl.2 u v e ne
      exact ⟨_,_,_,_,_,_,_,_,l,t,eq,by simp,N,by rw [hN]; omega,
        fun r hr => ⟨u,l.ends.2,(hR r hr).1⟩⟩
    obtain ⟨u,b,c,k,L,M,U,T,l,t,rfl,eq',_,_⟩ := p.split hj.le
    have sz := theorem5 hl l (h.parts l t).1
    have hmul := Nat.mul_le_mul_right d (by omega : j+1 ≤ j+j)
    rw [add_mul j j] at hmul
    exact ⟨_,_,_,_,_,_,_,_,l,t,rfl,eq',around F U,by omega,
      fun _ hr => mem_around.mp hr⟩
  refine ⟨_,_,_,_,_,_,_,_,l,t,eq,ek,N,hN,?_⟩
  intro r hr
  obtain ⟨v,hv,e⟩ := adj r hr
  obtain ⟨_,_,_,_,_,_,_,_,ll,lr,eb,ej,ea,_⟩ := l.cut hv
  have edge := Path.single (F := F) (hl.1 e)
  have f := edge.rev.append lr
  rw [show miss F s(v,r) = 0 by simp [miss,e],zero_add] at f
  exact ⟨_,_,(ll.use (by rw [ea]; exact subset_union_left.trans subset_union_right)).add
    (Can.edge (hl.1 e) (mem_union_left _ e)),⟨_,by omega,_,_,f⟩,by linarith [G.bound _ (hl.1 e)]⟩

omit [Fintype V] in
theorem Feasible.add (p : Feasible G F x y i a) (q : Feasible G F y z j b) :
    Feasible G F x z (i+j) (a+b) := by
  obtain ⟨_,s,_,_,p⟩ := p
  obtain ⟨_,t,_,_,q⟩ := q
  exact ⟨_,Nat.add_le_add s t,_,_,p.append q⟩

omit [Fintype V] in
theorem Feasible.rev (p : Feasible G F x y i a) : Feasible G F y x i a := by
  obtain ⟨_,s,_,_,p⟩ := p
  exact ⟨_,s,_,_,p.rev⟩

omit [Fintype V] in
theorem Feasible.relax (p : Feasible G F x y i a) (h : i ≤ j) : Feasible G F x y j a := by
  obtain ⟨_,s,p⟩ := p
  exact ⟨_,s.trans h,p⟩

def Plan (G : Graph V) (F B : Ed V) (x y : V) (k L : ℕ) (N M : Finset V) :=
  (Fintype.card V ≤ 6*k*#N ∧ Fintype.card V ≤ 6*k*#M) ∧
  (Feasible G F x y L (dist G x y) →
    Can G (F ∪ B) x y (dist G x y) ∨
    ∀ r ∈ N, ∀ s ∈ M, ∃ t w b, Can G (F ∪ B) x r t ∧ Can G (F ∪ B) y s w ∧
      Feasible G F r s L b ∧ t+w+b ≤ dist G x y + 4*G.W)

theorem plan (hl : Light G F d) (x y : V) (L : ℕ) {k : ℕ}
    (hk : 0 < k) (hn : Fintype.card V ≤ k*((j+1)*d)) :
    ∃ B ⊆ G.E, #B ≤ 2*j ∧ ∃ N M, Plan G F B x y k L N M := by
  have large : Fintype.card V ≤ 6*k*#(univ : Finset V) := by
    rw [card_univ]
    exact Nat.le_mul_of_pos_left _ (by omega)
  by_cases h : Feasible G F x y L (dist G x y)
  · obtain ⟨i,hi,A,Z,p⟩ := h
    by_cases small : i ≤ 2*j
    · refine ⟨A \ F,sdiff_subset.trans p.sub,p.cost.trans small,univ,univ,⟨large,large⟩,
        fun _ => .inl (p.use ?_)⟩
      intro e he
      by_cases h : e ∈ F
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
    have ht := tight_dist G x y
    obtain ⟨u,b,c,m,D,E,_,_,l,q,eq,ei,N,hN,n⟩ := side hl p ht (j := j) (by omega)
    rw [eq] at ht
    have rev : Tight G y u c := fun _ w => (ht.parts l q).2 _ w.rev
    obtain ⟨v,f,g,o,I,J,_,_,r,t,ec,em,M,hM,s⟩ := side hl q.rev rev (j := j) (by omega)
    have sz : ∀ A : Finset V, (j+1)*d ≤ 6*#A → Fintype.card V ≤ 6*k*#A :=
      fun A h => hn.trans ((Nat.mul_le_mul_left k h).trans (by apply le_of_eq; ring))
    let B := (D ∪ I) \ F
    have cb : #B ≤ 2*j := by
      unfold B
      rw [union_sdiff_distrib]
      exact (card_union_le ..).trans (by have := l.cost; have := r.cost; omega)
    refine ⟨B,sdiff_subset.trans (union_subset l.sub r.sub),cb,N,M,
      ⟨sz _ hN,sz _ hM⟩,fun _ => .inr ?_⟩
    intro a ha b' hb
    obtain ⟨t₁,w₁,h₁,p₁,le₁⟩ := n a ha
    obtain ⟨t₂,w₂,h₂,p₂,le₂⟩ := s b' hb
    have sub : D ∪ I ⊆ F ∪ B := by
      intro e he
      by_cases h : e ∈ F
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
    have mid : Feasible G F u v o g := ⟨_,le_rfl,_,_,t.rev⟩
    exact ⟨_,_,_,h₁.mono (union_subset subset_union_left (subset_union_left.trans sub)),
      h₂.mono (union_subset subset_union_left (subset_union_right.trans sub)),
      ((p₁.add mid).add p₂.rev).relax (by omega),by linarith⟩
  exact ⟨∅,empty_subset _,by simp,univ,univ,⟨large,large⟩,fun z => (h z).elim⟩

end WA
