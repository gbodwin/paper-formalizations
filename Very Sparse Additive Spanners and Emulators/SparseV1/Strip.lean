import SparseV1.Track

namespace SparseV1
open SimpleGraph Finset SlackSparsification
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Finset (Finset V)
abbrev area (S : Family V) := S.biUnion id
abbrev seg (f : ℕ → V) (a b : ℕ) := (Icc a b).image f

noncomputable def meet (C : Family V) (A : Finset V) :=
  C.filter fun c => ∃ x ∈ c, x ∈ A

theorem mm {C : Family V} {A c : Finset V} :
    c ∈ meet C A ↔ c ∈ C ∧ ∃ x ∈ c, x ∈ A := mem_filter

theorem meet_mono (C : Family V) {A B : Finset V} (h : A ⊆ B) : meet C A ⊆ meet C B := by
  intro c hc
  obtain ⟨hC,x,hx,ha⟩ := mm.mp hc
  exact mm.mpr ⟨hC,x,hx,h ha⟩

theorem area_mono {S T : Family V} (h : S ⊆ T) : area S ⊆ area T :=
  biUnion_subset_biUnion_of_subset_left id h

noncomputable abbrev clean (C S : Family V) := C \ meet C (area S)
noncomputable def exits (H : SimpleGraph V) (S : Family V) (f : ℕ → V) (a b : ℕ) :=
  (Ico a b).filter fun i => f i ∈ area S ∧ ¬H.Adj (f i) (f (i+1))

structure Strips (G : SimpleGraph V) (C : Family V) (d m : ℕ) (H : SimpleGraph V)
    (S : Family V) [Fintype V] : Prop where
  sub : H ≤ G
  cost : H.edgeFinset.card ≤ (area S).card + (meet C (area S)).card
  pack : ∀ T ⊆ S, T.card * m ≤ (meet C (area T)).card
  exactOn : ∀ P ∈ S, ∀ x ∈ P, ∀ y ∈ P,
    H.edist x y ≤ G.edist x y ∧ G.edist x y ≤ d

variable {G H : SimpleGraph V} {f : ℕ → V} {a b : ℕ}
omit [DecidableEq V] in
theorem along (K : SimpleGraph V) (hab : a ≤ b)
    (he : ∀ i ∈ Ico a b, K.Adj (f i) (f (i+1))) :
    K.edist (f a) (f b) ≤ ↑(b-a) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    apply (K.edist_triangle (v := f b)).trans
    have h := he b (mem_Ico.mpr ⟨hb,by omega⟩)
    have h' := ih (fun i hi => he i (Ico_subset_Ico le_rfl (Nat.le_succ _) hi))
    apply (add_le_add h' (edist_eq_one_iff_adj.mpr h).le).trans
    rw [Nat.succ_sub hb, Nat.cast_succ]

variable [Fintype V] {C S : Family V} {m d : ℕ}

theorem buy {J : SimpleGraph V} (t : Track G J f a b) (hHG : H ≤ G) (S : Family V) :
    ∃ K : SimpleGraph V, H ≤ K ∧ K ≤ G ∧
      K.edgeFinset.card ≤ H.edgeFinset.card + (seg f a b \ area S).card +
        (exits H S f a b).card ∧
      ∀ x ∈ seg f a b, ∀ y ∈ seg f a b,
        K.edist x y ≤ G.edist x y ∧ G.edist x y ≤ ↑(b-a) := by
  let M := (Ico a b).filter fun i => ¬H.Adj (f i) (f (i+1))
  let F := M.filter fun i => f i ∉ area S
  let E := M.image fun i => s(f i,f (i+1))
  let K := graphOfEdges (H.edgeFinset ∪ E)
  have hH : H ≤ K := le_graphOfEdges subset_union_left
  have hG : K ≤ G := by
    apply graphOfEdges_le
    refine union_subset (fun e he => mem_edgeFinset.mpr (edgeSet_mono hHG (mem_edgeFinset.mp he))) ?_
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp hi).1
    simpa using t.step ha hb
  have he (i) (hi : i ∈ Ico a b) : K.Adj (f i) (f (i+1)) := by
    by_cases had : H.Adj (f i) (f (i+1))
    · exact hH had
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact ⟨mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,had⟩,rfl⟩),(t.step ha hb).ne⟩
  refine ⟨K,hH,hG,?_,?_⟩
  · have hs : M ⊆ F ∪ exits H S f a b := by
      intro i hi
      obtain ⟨hi',hn⟩ := mem_filter.mp hi
      by_cases hv : f i ∈ area S
      · exact mem_union_right _ (mem_filter.mpr ⟨hi',hv,hn⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hi,hv⟩)
    have hf : F ⊆ Icc a b := fun _ hi =>
      Ico_subset_Icc_self (mem_filter.mp (mem_filter.mp hi).1).1
    have hc : F.card ≤ (seg f a b \ area S).card := by
      rw [← card_image_of_injOn (t.inj.mono (show (↑F : Set ℕ) ⊆ ↑(Icc a b) from hf))]
      apply card_le_card
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem f (hf hi),(mem_filter.mp hi).2⟩
    have h1 := (graphOfEdges_card_le (H.edgeFinset ∪ E)).trans (card_union_le _ _)
    have h2 : E.card ≤ M.card := card_image_le
    have h3 := (card_le_card hs).trans (card_union_le _ _)
    change (graphOfEdges _).edgeFinset.card ≤ _
    omega
  · have ord (i j) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) :
        K.edist (f i) (f j) ≤ G.edist (f i) (f j) ∧ G.edist (f i) (f j) ≤ ↑(b-a) := by
      rw [t.metric i j hai hij hjb]
      exact ⟨along K hij (fun k hk => he k (Ico_subset_Ico hai hjb hk)),
        ENat.natCast_le_natCast.mpr (by omega)⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases le_total i j with h|h
    · exact ord i j (mem_Icc.mp hi).1 h (mem_Icc.mp hj).2
    rw [K.edist_comm,G.edist_comm]
    exact ord j i (mem_Icc.mp hj).1 h (mem_Icc.mp hi).2

omit [Fintype V] in
theorem gain {T : Family V} (ht : T ⊆ S) (C : Family V) (P : Finset V) :
    (meet C (area T)).card + (meet (clean C S) P).card ≤
      (meet C (area (insert P T))).card := by
  have hd : Disjoint (meet C (area T)) (meet (clean C S) P) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    exact (mem_sdiff.mp (mm.mp hc').1).2 (meet_mono C (area_mono ht) hc)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset (meet_mono _ (area_mono (subset_insert _ _)))
  intro c hc
  obtain ⟨hC,x,hx,hp⟩ := mm.mp hc
  exact mm.mpr ⟨(mem_sdiff.mp hC).1,x,hx,mem_biUnion.mpr ⟨P,mem_insert_self _ _,hp⟩⟩

def Closed (G H : SimpleGraph V) (C S : Family V) (d m : ℕ) : Prop :=
  ∀ f a b, Track G H f a b → b-a ≤ d →
    (meet (clean C S) (seg f a b)).card < m + (exits H S f a b).card

theorem create (G : SimpleGraph V) (C : Family V) (d m : ℕ) (hm : 0 < m) :
    ∃ (H : SimpleGraph V) (S : Family V), Strips G C d m H S ∧ Closed G H C S d m := by
  let U := (univ : Finset (Family V)).filter fun T => ∃ K, Strips G C d m K T
  have hU : U.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,⊥,bot_le,?_,?_,?_⟩⟩
    · refine le_trans (b := 0) ?_ (Nat.zero_le _)
      apply le_of_eq; apply card_eq_zero.mpr; ext; simp
    · intro T ht; simp [subset_empty.mp ht]
    · simp
  obtain ⟨S,hS,hmax⟩ := exists_max_image U (fun T => (meet C (area T)).card) hU
  obtain ⟨H,h⟩ := (mem_filter.mp hS).2
  refine ⟨H,S,h,?_⟩
  intro f a b t hd
  by_contra! bad
  let P := seg f a b
  obtain ⟨K,hH,hG,hcost,hex⟩ := buy t h.sub S
  have hg := gain (S := S) (Subset.refl S) C P
  change m + _ ≤ (meet (clean C S) P).card at bad
  have hnew : Strips G C d m K (insert P S) := by
    refine ⟨hG,?_,?_,?_⟩
    · have harea : area (insert P S) = P ∪ area S := by simp [area]
      rw [harea,← sdiff_union_self_eq_union] at hg
      rw [harea,← sdiff_union_self_eq_union,card_union_of_disjoint sdiff_disjoint]
      have := h.cost
      change _ ≤ _ + (P \ area S).card + _ at hcost
      omega
    · intro T ht
      by_cases hp : P ∈ T
      · have hr : T.erase P ⊆ S := by
          intro Q hQ
          obtain ⟨hne,hq⟩ := mem_erase.mp hQ
          exact (mem_insert.mp (ht hq)).resolve_left hne
        have hg' := gain hr C P
        rw [insert_erase hp] at hg'
        rw [← card_erase_add_one hp,add_mul,one_mul]
        exact (Nat.add_le_add (h.pack _ hr) (show m ≤ _ from (Nat.le_add_right _ _).trans bad)).trans hg'
      apply h.pack
      intro Q hq
      exact (mem_insert.mp (ht hq)).resolve_left (fun e => hp (e ▸ hq))
    · intro Q hQ x hx y hy
      rcases mem_insert.mp hQ with rfl|hq
      · obtain ⟨he,hl⟩ := hex x hx y hy
        exact ⟨he,hl.trans (ENat.natCast_le_natCast.mpr hd)⟩
      obtain ⟨he,hl⟩ := h.exactOn Q hq x hx y hy
      exact ⟨(edist_anti hH).trans he,hl⟩
  have hc := hmax _ (mem_filter.mpr ⟨mem_univ _,K,hnew⟩)
  omega
end SparseV1
