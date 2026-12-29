import SubsetFT.Detour
namespace SubsetFT.Select
open Review Directed Path Sharp Rect
variable {n L : Nat} {G : Rel n} {s x t y : Fin n} {p : Fin n → Fin n}
variable {H : Edges n} {S X : Hit.V n}

theorem leastNat (P : Nat → Prop) {i} (h : P i) :
    ∃ d, P d ∧ ∀ j, P j → d ≤ j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ P j
    · obtain ⟨j,k,g⟩ := e
      exact ih j k g
    exact ⟨i,h,fun j p => Nat.le_of_not_gt (fun k => e ⟨j,k,p⟩)⟩

noncomputable def seed (G : Rel n) (s : Fin n) (p : Fin n → Fin n) (out : Out G (tree G p) (unit n) s) :=
  unweighted G s p ((List.finRange n).map (fun i => (p i,i))) out (by
    rintro i j ⟨_,rfl⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)

def Short (out : Out G (tree G p) (unit n) s) (x t : Fin n) (L : Nat) :=
  Piece (seed G s p out) x t (fun d => d+1 < L)

def ReadyAt (out : Out G (tree G p) (unit n) s) (x t : Fin n) (D : Edges n) :=
  ∀ H : Edges n, D ⊆ H → ∀ ct : ∀ i j, tree G p i j → (i,j) ∈ H,
  ∀ L, Short out x t L →
    let F := unweighted G s p H out ct
    F.goal x t [] ∨ F.Trip x t (fun a b => a ≤ level G s x + 1 ∧ b+1 < L) []

theorem ends (out : Out G (tree G p) (unit n) s) (x t : Fin n) :
    ∃ D : Edges n, D.length ≤ 2 ∧ ReadyAt out x t D := by
  by_cases e : ∃ i, Short out x t i
  · obtain ⟨_,k⟩ := e
    obtain ⟨i,q,least⟩ := leastNat (Short out x t) k
    obtain ⟨u,v,a,c,pre',_,l,bu,r,_,m⟩ := q
    have store : ∀ (H : Edges n) (ct : ∀ i j, tree G p i j → (i,j) ∈ H),
        Sub (cut (tree G p) (.vertex x)) ((unweighted G s p H out ct).store x []) :=
      fun _ ct _ _ h => ⟨⟨h.1.1,List.mem_append_right _ (ct _ _ h.1)⟩,h.2⟩
    rcases m with ⟨f,h⟩ | ⟨j,k,d,f,_,mid,_,g,opt,_,lim⟩
    · refine ⟨[(u,v)],by simp,?_⟩
      intro H sub ct L _
      left
      rintro _ ⟨_,z,le⟩
      have w : Walk ((unweighted G s p H out ct).store x []) (unit n) s v (a+1) :=
        .step (l.mono (store H ct)) ⟨⟨f.1,List.mem_append_right _ (sub List.mem_cons_self)⟩,f.2⟩
      exact ⟨_,w.append (r.mono (store H ct)),Nat.le_trans (h.2 z) le⟩
    refine ⟨[(u,j),(k,v)],by simp,?_⟩
    intro H sub ct L sh
    right
    have cap : a ≤ level G s x := by
      have ub : Best G (unit n) s u a := bu
      rw [← rank ub]
      exact Path.up pre'.1
    have := least L sh
    refine ⟨j,k,a+1,d,1+c,?_,mid,?_,opt,by omega,by omega⟩
    · exact .step (l.mono (store H ct)) ⟨⟨f.1,List.mem_append_right _ (sub List.mem_cons_self)⟩,f.2⟩
    exact (singleArc (H := (unweighted G s p H out ct).store x []) (w := unit n)
      (s := k) (u := v) ⟨⟨g.1,List.mem_append_right _ (sub (by simp))⟩,g.2⟩).append (r.mono (store H ct))
  exact ⟨[],by simp,fun _ _ _ L h => False.elim (e ⟨L,h⟩)⟩

/-- One H₀ for all block lengths, all blocks and all faults.
The tested paths may be any valid short detours for the given root tree.
No prior storage of their ends is assumed. -/
theorem lemma28 (out : Out G (tree G p) (unit n) s) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H : Edges n, H.length ≤ n+n*S.length*2 ∧ (∀ i j, tree G p i j → (i,j) ∈ H) ∧
    ∀ (y : Fin n) (z : Option (Fin n)) (L : Nat) (X : Hit.V n), X.Nodup → X.length ≤ L →
    (∀ x, x ∈ X → Below G (unit n) s p y x ∧ level G s x < level G s y + L) →
    (∀ u, z = some u → level G s y + 2*L ≤ level G s u) →
    ∃ Z : Edges n, Z.length^4 ≤ 588^4*(Path.strip G s p y z).length^4*S.length^3*L^2 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S → Short out x t L → Supports G (unit n) s t (.vertex x) (Z ++ H) := by
  obtain ⟨D,len,all⟩ := bundle (cross (List.finRange n) S)
    (fun i => ReadyAt out i.1 i.2) 2 (fun i => ends out i.1 i.2)
  let H := ((List.finRange n).map (fun i => (p i,i))) ++ D
  have ct : ∀ i j, tree G p i j → (i,j) ∈ H := by
    rintro i j ⟨_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  refine ⟨H,?_,ct,?_⟩
  · rw [cross_len,List.length_finRange] at len
    simp only [H,List.length_append,List.length_map,List.length_finRange]
    omega
  intro y z L X ndX size hx hz
  obtain ⟨Z,c,k⟩ := Path.lemma28 out ct y z L X S ndX nd size hx hz
  refine ⟨Z,c,?_⟩
  intro x a t b sh
  obtain ⟨_,sub,r⟩ := all (x,t) (cross_mem.mpr ⟨List.mem_finRange _,b⟩)
  rcases r H (fun _ h => List.mem_append_right _ (sub h)) ct L sh with easy|trip
  · exact Plan.growGoal (F := unweighted G s p H out ct) (D := Z) (by simp) easy
  exact k x a t b trip
end SubsetFT.Select
