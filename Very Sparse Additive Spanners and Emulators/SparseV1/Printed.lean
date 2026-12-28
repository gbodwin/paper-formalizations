import SparseV1.Choice
import SparseV1.LocalRepair
import SparseV1.Tradeoffs

namespace SparseV1.Original
open Finset SimpleGraph SlackSparsification
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  {C R S : Family V} {e m d L : ℕ}

theorem Clustering.measure (h : Clustering G e C) {T : Family V} (ht : T ⊆ C) :
    (area T).card = T.card * e := by
  have hd : (↑T : Set (Finset V)).PairwiseDisjoint id :=
    fun A hA B hB hne => h.apart _ (ht hA) _ (ht hB) hne
  rw [area,card_biUnion hd]
  change (∑ c ∈ T, c.card) = _
  rw [sum_congr rfl (fun c hc => (h.stars c (ht hc)).1)];simp

theorem Clustering.diam (h : Clustering G e C) {c : Finset V} (hc : c ∈ C)
    {x y : V} (hx : x ∈ c) (hy : y ∈ c) : G.edist x y ≤ 2 := by
  obtain ⟨_,z,_,hz⟩ := h.stars c hc
  have step (v) (hv : v ∈ c) : G.edist z v ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr (or_iff_not_imp_right.mpr fun he => hz _ hv (Ne.symm he))
  apply (G.edist_triangle (v:=z)).trans
  have h1 := step x hx
  rw [edist_comm] at h1
  exact (add_le_add h1 (step y hy)).trans (by norm_num)

theorem packing (B : Clustering G e C) (cat : Catalogue G R d) (hist : History R C m S)
    {T : Family V} (ht : T ⊆ S) : T.card*m*e ≤ (area (meet C (area T))).card := by
  obtain ⟨_,h⟩ := lemma_one cat hist
  rw [B.measure (T:=meet C (area T)) (filter_subset _ _)]
  exact Nat.mul_le_mul_right _ (h.pack _ ht)

noncomputable def stripEdges (G : SimpleGraph V) (S : Family V) :=
  G.edgeFinset.filter fun z => ∃ P ∈ S, ∀ x ∈ z, x ∈ P

noncomputable def loose (G : SimpleGraph V) (C : Family V) :=
  G.edgeFinset.filter fun z => ∀ x ∈ z, x ∉ area C

/-- A geodesic has no chords, so the induced edges on a strip are its path edges. -/
noncomputable def preliminary (G M : SimpleGraph V) (C S : Family V) :=
  M ⊔ graphOfEdges (stripEdges G S) ⊔ graphOfEdges (loose G C)

theorem before (B : Clustering G e C) (he : 0 < e) (cat : Catalogue G R d)
    (hist : History R C m S) (sub : M ≤ G) :
    preliminary G M C S ≤ G ∧
    (preliminary G M C S).edgeFinset.card ≤ M.edgeFinset.card + 2*Fintype.card V +
      Fintype.card V*e := by
  have hc : C.card ≤ Fintype.card V := by
    apply (Nat.le_mul_of_pos_right C.card he).trans
    rw [← B.measure (Subset.refl _)]
    exact card_le_univ _
  obtain ⟨J,_,hcj,hj⟩ := strip_union_bound cat hist hc
  have hsub : stripEdges G S ⊆ J.edgeFinset := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨had,P,hp,h⟩ := mem_filter.mp hz
      have hxy : G.Adj x y := by simpa using had
      exact mem_edgeFinset.mpr (hj P hp x (h _ (by simp)) y (h _ (by simp)) hxy)
  refine ⟨sup_le (sup_le sub (graphOfEdges_le (filter_subset _ _)))
    (graphOfEdges_le (filter_subset _ _)),?_⟩
  unfold preliminary
  rw [edges_sup,edges_sup]
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left ((graphOfEdges_card_le _).trans ((card_le_card hsub).trans hcj)) _))
    ((graphOfEdges_card_le _).trans (claim_one B)))

theorem exact_strip (cat : Catalogue G R d) (hist : History R C m S) {P : Finset V} (hp : P ∈ S)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (preliminary G M C S).edist x y ≤ G.edist x y := by
  obtain ⟨J,f,a,b,rfl,t,_,_⟩ := cat _ (hist.subset hp)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have aux (u v : ℕ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (preliminary G M C S).edist (f u) (f v) ≤ G.edist (f u) (f v) := by
    rw [t.metric u v (mem_Icc.mp hu).1 huv (mem_Icc.mp hv).2]
    apply along _ huv
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Ico.mp (Ico_subset_Ico (mem_Icc.mp hu).1 (mem_Icc.mp hv).2 hk)
    have h := t.step h1 h2
    refine Or.inl (Or.inr ⟨mem_filter.mpr ⟨by simpa using h,_,hp,?_⟩,h.ne⟩)
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact mem_image_of_mem _ (mem_Icc.mpr ⟨h1,h2.le⟩)
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,h2⟩)
  rcases le_total i j with hij|hji
  · exact aux i j hi hj hij
  rw [edist_comm,G.edist_comm]
  exact aux j i hj hi hji

theorem claim_three_path (B : Clustering G e C) (cat : Catalogue G R d)
    (hist : History R C m S) (stop : Stopped R C S m) (hm : 0 < m)
    (hs : S.card ≤ m) (mult : ∀ x y, G.Adj x y → M.edist x y ≤ L)
    {f : ℕ → V} {a b : ℕ} (t : Path G f a b) (hab : a ≤ b)
    (hav : Available R f a b d) (hd : b-a ≤ d) :
    (preliminary G M C S).edist (f a) (f b) ≤ ↑(b-a+(9*L+6)*(2*m)) := by
  let P := seg f a b
  let D := meet (clean C S) P ∪ S
  let H := preliminary G M C S
  have hc := claim_two stop hm B.apart hav hab hd hs
  have hD : D.card ≤ 2*m :=
    (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add hc.le hs)
  have hM : M ≤ H := le_sup_left.trans le_sup_left
  have mp (x y) (h : G.Adj x y) := (edist_anti hM).trans (mult _ _ h)
  refine (corrected t hab mp D ?_ ?_).trans
    (ENat.natCast_le_natCast.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _))
  · intro i hi hmiss
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have step := t.step hl hr
    have aux (x) (hx : x ∈ area C) (hx' : x ∈ P) (dist : G.edist (f i) x ≤ 1) :
        ∃ c ∈ D, ∃ z ∈ c, G.edist (f i) z ≤ 3 := by
      obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
      by_cases hh : c ∈ meet C (area S)
      · obtain ⟨_,z,hz,hz'⟩ := mm.mp hh
        obtain ⟨Q,hQ,hz'⟩ := mem_biUnion.mp hz'
        exact ⟨_,mem_union_right _ hQ,z,hz',(G.edist_triangle (v:=x)).trans
          ((add_le_add dist (B.diam hc hx hz)).trans (by norm_num))⟩
      exact ⟨_,mem_union_left _ (mm.mpr ⟨mem_sdiff.mpr ⟨hc,hh⟩,x,hx,hx'⟩),x,hx,
        dist.trans (by norm_num)⟩
    by_cases h : f i ∈ area C
    · exact aux _ h (mem_image_of_mem _ (mem_Icc.mpr ⟨hl,hr.le⟩)) (by simp)
    by_cases h' : f (i+1) ∈ area C
    · exact aux _ h' (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hr⟩)) (edist_eq_one_iff_adj.mpr step).le
    exact (hmiss (Or.inr ⟨mem_filter.mpr ⟨by simpa using step,by intro z hz;rcases Sym2.mem_iff.mp hz with rfl|rfl;exact h;exact h'⟩,step.ne⟩)).elim
  intro c hc x hx y hy
  rcases mem_union.mp hc with h|h
  · exact Or.inr (B.diam (mem_sdiff.mp (mm.mp h).1).1 hx hy)
  exact Or.inl (exact_strip cat hist h hx hy)

theorem claim_three (B : Clustering G e C) (he : 0 < e) (hm : 0 < m)
    (hn : Fintype.card V ≤ m*m*e) (cat : Catalogue G R (Fintype.card V))
    (hist : History R C m S) (stop : Stopped R C S m)
    (choices : ∀ x y, G.Reachable x y → ∃ f : ℕ → V, f 0 = x ∧ f (G.dist x y) = y ∧
      Path G f 0 (G.dist x y) ∧ Available R f 0 (G.dist x y) (Fintype.card V))
    (sub : M ≤ G) (mult : ∀ x y, G.Adj x y → M.edist x y ≤ L) :
    Spans G (preliminary G M C S) (M.edgeFinset.card + 2*Fintype.card V + Fintype.card V*e)
      ((9*L+6)*(2*m)) := by
  obtain ⟨hG,cost⟩ := before B he cat hist sub
  have hs := (packing B cat hist (Subset.refl S)).trans ((card_le_univ _).trans hn)
  have hS := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hs he) hm
  refine ⟨hG,cost,?_⟩
  intro x y
  refine ⟨edist_anti hG,?_⟩
  by_cases hr : G.Reachable x y
  · obtain ⟨f,hx,hy,t,ha⟩ := choices x y hr
    have hc := card_le_univ (seg f 0 (G.dist x y))
    rw [seg,card_image_of_injOn t.inj,Nat.card_Icc] at hc
    have h := claim_three_path B cat hist stop hm hS mult t (Nat.zero_le _) ha (by omega)
    rw [hx,hy,Nat.sub_zero,Nat.cast_add,hr.coe_dist_eq_edist] at h
    exact h
  simp [edist_eq_top_of_not_reachable hr]

theorem algorithm_three (G : SimpleGraph V) (he : 0 < e) (hm : 0 < m)
    (hn : Fintype.card V ≤ m*m*e) :
    let n := Fintype.card V
    ∃ (w : V → ℕ) (C S : Family V) (M : SimpleGraph V),
      Ranked w ∧ Clustering G e C ∧ History (pool G w n) C m S ∧ Stopped (pool G w n) C S m ∧
      M ≤ G ∧ M.edgeFinset.card ≤ 4*n ∧ (∀ x y, G.Adj x y → M.edist x y ≤ ↑(2*scale n)) ∧
      Spans G (preliminary G M C S) (7*n*e) ((18*scale n+6)*(2*m)) := by
  intro n
  obtain ⟨w,hw⟩ := ranked_exists V
  obtain ⟨C,hc⟩ := cluster G e he
  obtain ⟨S,hs,stop⟩ := finish (pool G w n) C hm
  obtain ⟨M,sub,cost,mult⟩ := small_mult G
  have choices : ∀ x y, G.Reachable x y → ∃ f : ℕ → V, f 0 = x ∧ f (G.dist x y) = y ∧
      Path G f 0 (G.dist x y) ∧ Available (pool G w n) f 0 (G.dist x y) n := by
    intro x y hr
    obtain ⟨f,hx,hy,t⟩ := best_exists w hr
    exact ⟨f,hx,hy,t.t,t.available⟩
  obtain ⟨hle,hcost,hd⟩ := claim_three hc he hm hn (catalogue G hw n) hs stop choices sub mult
  rw [show 9*(2*scale (Fintype.card V))=18*scale n by unfold n;omega] at hd
  refine ⟨w,C,S,M,hw,hc,hs,stop,sub,cost,mult,hle,hcost.trans ?_,hd⟩
  unfold n
  nlinarith [Nat.le_mul_of_pos_right (Fintype.card V) he]
end SparseV1.Original
