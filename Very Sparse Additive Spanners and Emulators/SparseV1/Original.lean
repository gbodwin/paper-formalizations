import SparseV1.Count

namespace SparseV1.Original
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Algorithm 1, including the center in its own cluster. -/
structure Clustering (G : SimpleGraph V) (e : ℕ) (C : Family V) : Prop where
  stars : ∀ c ∈ C, c.card = e ∧ ∃ u ∈ c, ∀ x ∈ c, x ≠ u → G.Adj u x
  apart : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint c c'
  stopped : ∀ u ∉ area C, (G.neighborFinset u \ area C).card < e-1

theorem cluster (G : SimpleGraph V) (e : ℕ) (he : 0 < e) : ∃ C, Clustering G e C := by
  let valid := fun C : Family V =>
    (∀ c ∈ C, c.card = e ∧ ∃ u ∈ c, ∀ x ∈ c, x ≠ u → G.Adj u x) ∧
    ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint c c'
  let U := univ.filter valid
  obtain ⟨C,hC,hmax⟩ := exists_max_image U card ⟨∅,by simp [U,valid]⟩
  obtain ⟨hs,hd⟩ := (mem_filter.mp hC).2
  refine ⟨C,hs,hd,?_⟩
  intro u hu
  by_contra! bad
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq bad
  let c := insert u D
  have hn : u ∉ D := fun h => (G.loopless.irrefl u) (by simpa using (mem_sdiff.mp (hD h)).1)
  have dis : ∀ t ∈ C, Disjoint c t := by
    intro t ht
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    have hxa : x ∈ area C := mem_biUnion.mpr ⟨t,ht,hxt⟩
    rcases mem_insert.mp hx with rfl|h
    · exact hu hxa
    exact (mem_sdiff.mp (hD h)).2 hxa
  have hc : c ∉ C := by
    intro h
    exact hu (mem_biUnion.mpr ⟨c,h,mem_insert_self _ _⟩)
  have hnew : insert c C ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · refine ⟨by rw [card_insert_of_notMem hn,hcard];omega,u,mem_insert_self _ _,?_⟩
        intro x hx hne
        simpa using (mem_sdiff.mp (hD ((mem_insert.mp hx).resolve_left hne))).1
      exact hs t h
    intro s hs t ht hne
    rcases mem_insert.mp hs with rfl|h
    · exact dis t ((mem_insert.mp ht).resolve_left hne.symm)
    rcases mem_insert.mp ht with rfl|ht
    · exact (dis _ h).symm
    exact hd _ h _ ht hne
  have := hmax _ hnew
  rw [card_insert_of_notMem hc] at this
  omega

theorem claim_one {G : SimpleGraph V} {C : Family V} {e : ℕ} (B : Clustering G e C) :
    (G.edgeFinset.filter fun z => ∀ x ∈ z, x ∉ area C).card ≤ Fintype.card V * e := by
  let F := fun u => if u ∈ area C then (∅ : Finset (Sym2 V)) else
    (G.neighborFinset u \ area C).image fun x => s(u,x)
  apply le_trans (b := (univ.biUnion F).card)
  · apply card_le_card
    intro z hz
    induction z using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨he,hu⟩ := mem_filter.mp hz
      refine mem_biUnion.mpr ⟨x,mem_univ _,?_⟩
      unfold F
      rw [ite_eq_right (hu x (by simp))]
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨by simpa using he,hu y (by simp)⟩,rfl⟩
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _ : V, e)
  · apply sum_le_sum
    intro x _
    unfold F
    split
    · simp
    next h => exact card_image_le.trans ((B.stopped x h).le.trans (Nat.sub_le _ _))
  simp

variable {G : SimpleGraph V} {C S R : Family V} {m d a b : ℕ} {f : ℕ → V}

/-- R is a family of designated paths represented by their vertex sets.
The geometric hypothesis is the interval intersection property on those paths. -/
def Interval (R : Family V) (f : ℕ → V) (a b : ℕ) : Prop :=
  ∀ P ∈ R, ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, f i ∈ P → f j ∈ P →
    ∀ z, i ≤ z → z ≤ j → f z ∈ P

def Eligible (C S : Family V) (m : ℕ) (P : Finset V) : Prop :=
  (meet S P).card ≤ m ∧ (meet (clean C S) P).card = m

inductive History (R C : Family V) (m : ℕ) : Family V → Prop
  | start : History R C m ∅
  | add {S P} : History R C m S → P ∈ R → Eligible C S m P → History R C m (insert P S)

def Stopped (R C S : Family V) (m : ℕ) := ∀ P ∈ R, ¬Eligible C S m P

theorem finish (R C : Family V) (hm : 0 < m) :
    ∃ S, History R C m S ∧ Stopped R C S m := by
  let D := univ.filter (History R C m)
  obtain ⟨S,hS,hmax⟩ := exists_max_image D (fun T => (meet C (area T)).card)
    ⟨∅,mem_filter.mpr ⟨mem_univ _,.start⟩⟩
  have hs := (mem_filter.mp hS).2
  refine ⟨S,hs,?_⟩
  intro P hP he
  have h := hmax (insert P S) (mem_filter.mpr ⟨mem_univ _,hs.add hP he⟩)
  have h' := gain (Subset.refl S) C P
  rw [he.2] at h'
  omega

omit [Fintype V] in
theorem History.subset (h : History R C m S) : S ⊆ R := by
  induction h with
  | start => exact empty_subset _
  | add _ hp _ ih => exact insert_subset hp ih

theorem source_exits {H J : SimpleGraph V} (h : Strips G C d m H S)
    (t : Track G J f a b) (hi : Interval S f a b) :
    (exits H S f a b).card ≤ (meet S (seg f a b)).card := by
  let X := exits H S f a b
  have cov : ∀ i ∈ X, ∃ P ∈ S, f i ∈ P := by
    intro i h'
    exact mem_biUnion.mp (mem_filter.mp h').2.1
  choose! P hp hx using cov
  have idx (i) (h' : i ∈ X) : i ∈ Icc a b := Ico_subset_Icc_self (mem_filter.mp h').1
  have no (i) (h' : i ∈ X) (j) (hj : j ∈ X) (eq : P i = P j) : ¬i < j := by
    intro hij
    obtain ⟨hi',_,hn⟩ := mem_filter.mp h'
    have hv := hi _ (hp i h') i (idx i h') j (idx j hj) (hx i h')
      (eq.symm ▸ hx j hj) (i+1) (by omega) hij
    have ha := t.step (mem_Ico.mp hi').1 (mem_Ico.mp hi').2
    have hs := (h.exactOn _ (hp i h') _ (hx i h') _ hv).1.trans (edist_eq_one_iff_adj.mpr ha).le
    exact hn ((edist_le_one_iff_adj_or_eq.mp hs).resolve_right ha.ne)
  apply card_le_card_of_injOn P
  · intro i h'
    exact mm.mpr ⟨hp i h',_,hx i h',mem_image_of_mem f (idx i h')⟩
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (no j hj i hi eq.symm)) (le_of_not_gt (no i hi j hj eq))

/-- R lists the prescribed geodesics of length at most d. J can be the empty
graph, so only the geometric part of Track matters in this statement. -/
def Catalogue (G : SimpleGraph V) (R : Family V) (d : ℕ) : Prop :=
  ∀ P ∈ R, ∃ (J : SimpleGraph V), ∃ f a b, P = seg f a b ∧ Track G J f a b ∧
    b-a ≤ d ∧ Interval R f a b

theorem lemma_one (cat : Catalogue G R d) (hist : History R C m S) :
    ∃ H, Strips G C d m H S := by
  induction hist with
  | start =>
    refine ⟨⊥,bot_le,?_,?_,?_⟩
    · refine le_trans (b := 0) ?_ (Nat.zero_le _)
      apply le_of_eq;apply card_eq_zero.mpr;ext;simp
    · intro T ht;simp [subset_empty.mp ht]
    · simp
  | @add S P hist hp he ih =>
    obtain ⟨H,h⟩ := ih
    obtain ⟨J,f,a,b,rfl,t,hd,hi⟩ := cat P hp
    let P := seg f a b
    have hexit := (source_exits h t (fun Q hQ => hi Q (hist.subset hQ))).trans he.1
    obtain ⟨K,hH,hG,hcost,hex⟩ := buy t h.sub S
    refine ⟨K,hG,?_,?_,?_⟩
    · have hg := gain (Subset.refl S) C (seg f a b)
      rw [he.2] at hg
      have harea : area (insert (seg f a b) S) = (seg f a b \ area S) ∪ area S := by
        rw [sdiff_union_self_eq_union]; simp [area]
      rw [harea] at hg
      rw [harea,card_union_of_disjoint sdiff_disjoint]
      have := h.cost
      omega
    · intro T ht
      by_cases hP : P ∈ T
      · have hr : T.erase P ⊆ S := by
          intro Q hQ
          obtain ⟨hne,hq⟩ := mem_erase.mp hQ
          exact (mem_insert.mp (ht hq)).resolve_left hne
        have hg := gain hr C (seg f a b)
        rw [he.2] at hg
        change _ ≤ (meet C (area (insert P (T.erase P)))).card at hg
        rw [insert_erase hP] at hg
        rw [← card_erase_add_one hP,add_mul,one_mul]
        exact (Nat.add_le_add_right (h.pack _ hr) _).trans hg
      apply h.pack
      intro Q hq
      exact (mem_insert.mp (ht hq)).resolve_left (fun eq => hP (eq ▸ hq : seg f a b ∈ T))
    · intro Q hQ x hx y hy
      rcases mem_insert.mp hQ with rfl|hq
      · obtain ⟨he,hl⟩ := hex x hx y hy
        exact ⟨he,hl.trans (ENat.natCast_le_natCast.mpr hd)⟩
      obtain ⟨he,hl⟩ := h.exactOn Q hq x hx y hy
      exact ⟨(edist_anti hH).trans he,hl⟩

theorem strip_union_bound (cat : Catalogue G R d) (hist : History R C m S)
    (hc : C.card ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card ≤ 2*Fintype.card V ∧
      ∀ P ∈ S, ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → H.Adj x y := by
  obtain ⟨H,h⟩ := lemma_one cat hist
  refine ⟨H,h.sub,h.cost.trans ?_,?_⟩
  · rw [two_mul]; exact Nat.add_le_add (card_le_univ _) ((card_filter_le _ _).trans hc)
  intro P hp x hx y hy hxy
  exact (edist_le_one_iff_adj_or_eq.mp ((h.exactOn _ hp _ hx _ hy).1.trans
    (edist_eq_one_iff_adj.mpr hxy).le)).resolve_right hxy.ne

omit [Fintype V] in
theorem pivot (C : Family V) (dis : ∀ c ∈ C, ∀ u ∈ C, c ≠ u → Disjoint c u)
    (hab : a ≤ b) (hm : 0 < m) (hc : m ≤ (meet C (seg f a b)).card) :
    ∃ j ∈ Icc a b, (meet C (seg f a j)).card = m ∧ f j ∈ area C := by
  let D := (Icc a b).filter fun j => m ≤ (meet C (seg f a j)).card
  have hn : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨hab,le_rfl⟩,hc⟩⟩
  let j := D.min' hn
  obtain ⟨hj,hge⟩ := mem_filter.mp (show j ∈ D from D.min'_mem hn)
  let F := meet C ((Ico a j).image f)
  have hf : F.card < m := by
    by_cases he : a = j
    · simpa [F,he,meet] using hm
    have haj : a < j := lt_of_le_of_ne (mem_Icc.mp hj).1 he
    have eq : Ico a j = Icc a (j-1) := by ext; simp;omega
    by_contra! hlt
    have hle : j ≤ j-1 := D.min'_le _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨by omega,by have := (mem_Icc.mp hj).2;omega⟩,by simpa [F,eq,seg] using hlt⟩)
    omega
  have atj (u) (hu : u ∈ meet C (seg f a j)) (hn : u ∉ F) : f j ∈ u := by
    obtain ⟨hC,x,hx,hp⟩ := mm.mp hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    rcases hr.eq_or_lt with rfl|h
    · exact hx
    exact (hn (mm.mpr ⟨hC,_,hx,mem_image_of_mem f (mem_Ico.mpr ⟨hl,h⟩)⟩)).elim
  obtain ⟨u,hu,hnu⟩ := not_subset.mp (show ¬meet C (seg f a j) ⊆ F from
    fun h => hf.not_ge (hge.trans (card_le_card h)))
  have hju := atj u hu hnu
  have hU := (mm.mp hu).1
  refine ⟨j,hj,le_antisymm ?_ hge,mem_biUnion.mpr ⟨u,hU,hju⟩⟩
  have hs : meet C (seg f a j) ⊆ insert u F := by
    intro v hv
    by_cases hf' : v ∈ F
    · exact mem_insert_of_mem hf'
    have eq : v = u := by
      by_contra hne
      exact Finset.disjoint_left.mp (dis v (mm.mp hv).1 u hU hne) (atj v hv hf') hju
    exact mem_insert.mpr (Or.inl eq)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans hf)

def Available (R : Family V) (f : ℕ → V) (a b d : ℕ) : Prop :=
  ∀ i j, a ≤ i → i ≤ j → j ≤ b → j-i ≤ d → seg f i j ∈ R

omit [Fintype V] in
theorem progress (stop : Stopped R C S m) (hm : 0 < m)
    (dis : ∀ c ∈ C, ∀ u ∈ C, c ≠ u → Disjoint c u)
    (hav : Available R f a b d) (hab : a ≤ b)
    (hc : m ≤ (meet (clean C S) (seg f a b)).card) :
    ∃ j ∈ Icc a b, (meet (clean C S) (seg f a j)).card = m ∧ f j ∉ area S ∧
      (d < j-a ∨ m < (meet S (seg f a j)).card) := by
  obtain ⟨j,hj,he,hf⟩ := pivot _ (fun c h u h' =>
    dis c (mem_sdiff.mp h).1 u (mem_sdiff.mp h').1) hab hm hc
  obtain ⟨c,hd,hx⟩ := mem_biUnion.mp hf
  refine ⟨j,hj,he,fun h => (mem_sdiff.mp hd).2
    (mm.mpr ⟨(mem_sdiff.mp hd).1,_,hx,h⟩),?_⟩
  by_contra! bad
  exact stop _ (hav a j le_rfl (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 bad.1) ⟨bad.2,he⟩

omit [Fintype V] in
theorem claim_two (stop : Stopped R C S m) (hm : 0 < m)
    (dis : ∀ c ∈ C, ∀ u ∈ C, c ≠ u → Disjoint c u)
    (hav : Available R f a b d) (hab : a ≤ b) (hd : b-a ≤ d) (hs : S.card ≤ m) :
    (meet (clean C S) (seg f a b)).card < m := by
  by_contra! bad
  obtain ⟨j,hj,_,_,h⟩ := progress stop hm dis hav hab bad
  have := (mem_Icc.mp hj).2
  exact (h.resolve_left (by omega)).not_ge ((card_filter_le _ _).trans hs)

omit [Fintype V] in
/-- Lemma 3 with the necessary incomplete-block correction. Each full block
ends at a clean vertex. Convex intersection makes all its direct strip hits
unavailable to the tail, even when the length alternative fails. -/
theorem blocks (stop : Stopped R C S m) (hm : 0 < m)
    (dis : ∀ c ∈ C, ∀ u ∈ C, c ≠ u → Disjoint c u)
    (hav : Available R f a b d) (hab : a ≤ b) (conv : Interval S f a b) :
    (meet (clean C S) (seg f a b)).card * d ≤
      (b-a)*m + ((meet S (seg f a b)).card + m)*d := by
  induction hlen : b-a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hc : m ≤ (meet (clean C S) (seg f a b)).card
    case neg =>
      exact (Nat.mul_le_mul_right d (show _ ≤ (meet S (seg f a b)).card + m from
        (le_of_not_ge hc).trans (Nat.le_add_left _ _))).trans (Nat.le_add_left _ _)
    obtain ⟨j,hj,he,hjS,hpay⟩ := progress stop hm dis hav hab hc
    obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
    by_cases h : j = b
    · subst j
      rw [he]
      exact (Nat.mul_le_mul_right d (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
    have hj' : j+1 ≤ b := by omega
    have sub : Icc (j+1) b ⊆ Icc a b := Icc_subset_Icc (by omega) le_rfl
    have it := ih (b-(j+1)) (by omega)
      (fun i k hi => hav i k (by omega)) hj'
      (fun P hp i hi k hk => conv P hp i (sub hi) k (sub hk)) rfl
    have cnt : (meet (clean C S) (seg f a b)).card ≤
        m + (meet (clean C S) (seg f (j+1) b)).card := by
      rw [← he]
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro c hc'
      obtain ⟨hC,x,hx,hs⟩ := mm.mp hc'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk
      rcases lt_or_ge j k with h'|h'
      · exact mem_union_right _ (mm.mpr ⟨hC,_,hx,mem_image_of_mem f (mem_Icc.mpr ⟨h',hr⟩)⟩)
      exact mem_union_left _ (mm.mpr ⟨hC,_,hx,mem_image_of_mem f (mem_Icc.mpr ⟨hl,h'⟩)⟩)
    have ds : Disjoint (meet S (seg f a j)) (meet S (seg f (j+1) b)) := by
      apply Finset.disjoint_left.mpr
      intro P h1 h2
      obtain ⟨hp,x,hx,hx'⟩ := mm.mp h1
      obtain ⟨_,y,hy,hy'⟩ := mm.mp h2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy'
      exact hjS (mem_biUnion.mpr ⟨P,hp,conv P hp i
        (Icc_subset_Icc le_rfl hjb hi) k (sub hk) hx hy j (mem_Icc.mp hi).2
          (le_trans (Nat.le_succ _) (mem_Icc.mp hk).1)⟩)
    have hs : (meet S (seg f a j)).card + (meet S (seg f (j+1) b)).card ≤
        (meet S (seg f a b)).card := by
      rw [← card_union_of_disjoint ds]
      exact card_le_card (union_subset (meet_mono _ (image_mono f (Icc_subset_Icc le_rfl hjb)))
        (meet_mono _ (image_mono f sub)))
    have paid : m*d ≤ (j-a)*m + (meet S (seg f a j)).card*d := by
      rcases hpay with hd|ht
      · rw [mul_comm m];exact (Nat.mul_le_mul_right m hd.le).trans (Nat.le_add_right _ _)
      exact (Nat.mul_le_mul_right d ht.le).trans (Nat.le_add_left _ _)
    have hl : j-a+(b-(j+1)) ≤ n := by omega
    apply (Nat.mul_le_mul_right d cnt).trans
    rw [add_mul]
    apply (Nat.add_le_add paid it).trans
    have ht := Nat.mul_le_mul_right m hl
    have ht' := Nat.mul_le_mul_right d hs
    simp only [add_mul] at *
    omega

omit [Fintype V] in
theorem lemma_three (stop : Stopped R C S m) (hm : 0 < m)
    (dis : ∀ c ∈ C, ∀ u ∈ C, c ≠ u → Disjoint c u)
    (hav : Available R f a b d) (hab : a ≤ b) (conv : Interval S f a b)
    (big : 4*m ≤ (meet (clean C S) (seg f a b)).card)
    (few : 2*(meet S (seg f a b)).card < (meet (clean C S) (seg f a b)).card) :
    (meet (clean C S) (seg f a b)).card*d ≤ 4*(b-a)*m := by
  have h := blocks stop hm dis hav hab conv
  have h' : 4*((meet S (seg f a b)).card+m) ≤ 3*(meet (clean C S) (seg f a b)).card := by omega
  nlinarith [Nat.mul_le_mul_right d h']


/-- One vertex, one clean cluster, no strips. Even for arbitrarily large
positive cutoffs the only path has length zero. -/
theorem short_remainder (d : ℕ) (hd : 0 < d) :
    ∃ (C R : Family (Fin 1)) (f : ℕ → Fin 1),
      Clustering ⊥ 1 C ∧ Catalogue ⊥ R d ∧ History R C 2 ∅ ∧ Stopped R C ∅ 2 ∧
      Available R f 0 0 d ∧ Track ⊥ ⊥ f 0 0 ∧
      (meet (clean C ∅) (seg f 0 0)).card = 1 ∧
      2*(meet ∅ (seg f 0 0)).card < 1 ∧
      4*(0-0:ℕ)*2 < (meet (clean C ∅) (seg f 0 0)).card*d := by
  let C : Family (Fin 1) := {{0}}
  let f := fun _ : ℕ => (0 : Fin 1)
  have t : Track ⊥ ⊥ f 0 0 := by
    constructor
    · intro i j _ _ h; simp [f,show j = 0 by omega]
    · intro i j _ hij hj;omega
  have he : seg f 0 0 = ({0} : Finset (Fin 1)) := by simp [seg,f]
  have hc : (meet (clean C ∅) (seg f 0 0)).card = 1 := by simp [he,C,clean,area,meet,filter_singleton]
  refine ⟨C,C,f,?_,?_,.start,?_,?_,t,hc,by simp [meet],by simpa [hc] using hd⟩
  · refine ⟨?_,?_,?_⟩
    · intro c h
      have hh : c = {0} := mem_singleton.mp h
      rw [hh];simp
    · simp [C]
    intro u hu
    exact (hu (by simp [C,area,Subsingleton.elim u 0])).elim
  · intro P hp
    refine ⟨⊥,f,0,0,(mem_singleton.mp hp).trans he.symm,t,by omega,?_⟩
    intro Q hQ i hi j hj hx hy z _ _
    exact hx
  · intro P hp hbad
    have eq := hbad.2
    rw [show P = seg f 0 0 from (mem_singleton.mp hp).trans he.symm,hc] at eq
    omega
  · intro i j _ _ hj _
    rw [show i = 0 by omega,show j = 0 by omega,he]
    exact mem_singleton_self _
end SparseV1.Original
