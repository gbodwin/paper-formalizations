import SparseV1.Route

namespace SparseV1
open Finset SimpleGraph SlackSparsification.SubsetPlusTwo
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  {C S : Family V} {d m e a b : ℕ} {f : ℕ → V}

theorem sections (h : Closed G H C S d m) (t : Track G H f a b)
    (hab : a ≤ b) (q : ℕ) (hlen : b-a ≤ q*d) :
    (meet (clean C S) (seg f a b)).card ≤ (q+1)*m + (exits H S f a b).card := by
  induction q generalizing a with
  | zero => simpa using (h f a b t (by simp at hlen; omega)).le
  | succ q ih =>
    rw [Nat.succ_mul] at hlen
    by_cases hd : b-a ≤ d
    · exact (h _ _ _ t hd).le.trans (Nat.add_le_add_right
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)
    let j := a + d
    have haj : a ≤ j := by unfold j; omega
    have hjb : j ≤ b := by unfold j; omega
    have h1 := h f a j (t.sub le_rfl hjb) (by unfold j;omega)
    have h2 := ih (t.sub haj le_rfl) hjb (by unfold j;omega)
    let D := clean C S
    have hc : meet D (seg f a b) ⊆ meet D (seg f a j) ∪ meet D (seg f j b) := by
      intro c hc
      obtain ⟨hC,x,hx,hp⟩ := mm.mp hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      rcases le_total i j with h'|h'
      · exact mem_union_left _ (mm.mpr ⟨hC,_,hx,mem_image_of_mem f (mem_Icc.mpr ⟨hl,h'⟩)⟩)
      exact mem_union_right _ (mm.mpr ⟨hC,_,hx,mem_image_of_mem f (mem_Icc.mpr ⟨h',hr⟩)⟩)
    have he : (exits H S f a j).card + (exits H S f j b).card ≤ (exits H S f a b).card := by
      have hd' : Disjoint (exits H S f a j) (exits H S f j b) := by
        apply Finset.disjoint_left.mpr
        intro i hi hi'
        exact (mem_Ico.mp (mem_filter.mp hi).1).2.not_ge (mem_Ico.mp (mem_filter.mp hi').1).1
      rw [← card_union_of_disjoint hd']
      exact card_le_card (union_subset (filter_subset_filter _ (Ico_subset_Ico le_rfl hjb))
        (filter_subset_filter _ (Ico_subset_Ico haj le_rfl)))
    apply ((card_le_card hc).trans (card_union_le _ _)).trans
    apply (Nat.add_le_add h1.le h2).trans
    rw [Nat.succ_mul (q+1)]
    omega

variable [Fintype V]
theorem distinct_exits (h : Strips G C d m H S) (t : Track G H f a b) :
    (exits H S f a b).card ≤ (near C S (seg f a b)).card := by
  let E := exits H S f a b
  have cov : ∀ i ∈ E, ∃ P ∈ S, f i ∈ P := by
    intro i hi
    exact mem_biUnion.mp (mem_filter.mp hi).2.1
  choose! P hp hmem using cov
  have no (i) (hi : i ∈ E) (j) (hj : j ∈ E) (eq : P i = P j) : ¬i < j := by
    intro hij
    obtain ⟨hi',_,hn⟩ := mem_filter.mp hi
    exact hn (t.tight i j (mem_Ico.mp hi').1 hij (mem_Ico.mp (mem_filter.mp hj).1).2.le
      (h.exactOn _ (hp i hi) _ (hmem i hi) _ (eq.symm ▸ hmem j hj)).1)
  apply card_le_card_of_injOn P
  · intro i hi
    exact mem_filter.mpr ⟨hp i hi,_,mem_union_left _ (hmem i hi),
      mem_image_of_mem f (Ico_subset_Icc_self (mem_filter.mp hi).1)⟩
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (no j hj i hi eq.symm)) (le_of_not_gt (no i hi j hj eq))

theorem volume (B : ClusteringCertificate G e) (h : Strips G B.clusters d m H S)
    {T : Family V} (ht : T ⊆ S) :
    T.card*m*e ≤ (area (meet B.clusters (area T))).card := by
  let D := meet B.clusters (area T)
  have sub : D ⊆ B.clusters := filter_subset _ _
  apply (Nat.mul_le_mul_right e (h.pack _ ht)).trans
  have hd : (↑D : Set (Finset V)).PairwiseDisjoint id :=
    fun A hA B' hB hne => B.pairwise_disjoint _ (sub hA) _ (sub hB) hne
  rw [area,card_biUnion hd]
  change D.card * e ≤ ∑ c ∈ D, c.card
  rw [sum_congr rfl (fun c hc => B.cluster_card c (sub hc))]; simp

structure Base (G : SimpleGraph V) (e d m : ℕ) where
  B : ClusteringCertificate G e
  H : SimpleGraph V
  S : Family V
  good : Strips G B.clusters d m H S
  stop : Closed G H B.clusters S d m
  K : SimpleGraph V
  sub : K ≤ G
  cost : K.edgeFinset.card ≤ 8 * Fintype.card V * e
  base : B.base ≤ K
  strips : H ≤ K
  mult : ∀ x y, G.Adj x y → K.edist x y ≤ ↑(2 * scale (Fintype.card V))

noncomputable local instance (priority := high) (G : SimpleGraph V) : Fintype G.edgeSet := G.fintypeEdgeSet
theorem edges_sup (G H : SimpleGraph V) : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
  ext; simp

theorem build (G : SimpleGraph V) (d : ℕ) (he : 0 < e) (hm : 0 < m) :
    Nonempty (Base G e d m) := by
  obtain ⟨B⟩ := clusteringCertificate_exists G e he
  obtain ⟨H,S,h,stop⟩ := create G B.clusters d m hm
  obtain ⟨M,hM,hc,hmul⟩ := small_mult G
  refine ⟨⟨B,H,S,h,stop,B.base ⊔ H ⊔ M,sup_le (sup_le B.base_le h.sub) hM,?_,
    le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    fun x y hxy => (edist_anti le_sup_right).trans (hmul x y hxy)⟩⟩
  rw [edges_sup,edges_sup]
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  have hq := (Nat.le_mul_of_pos_right _ he).trans B.cluster_count
  have hh := h.cost.trans (Nat.add_le_add (card_le_univ _) ((card_filter_le _ _).trans hq))
  have hn := Nat.le_mul_of_pos_right (Fintype.card V) he
  have := B.edge_budget
  nlinarith

end SparseV1
