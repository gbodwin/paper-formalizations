import VeryFaulty.Round
namespace VeryFaulty.Source.BFS
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {R : Rel V} {s t x y : V} {i j : ℕ}

noncomputable def layer (R : Rel V) (t : V) (i : ℕ) := by
  classical
  exact univ.filter fun x => Best R x t i

noncomputable def preds (R : Rel V) (y : V) := by
  classical
  exact univ.filter fun x => R x y

omit [DecidableEq V] in
theorem in_layer : x ∈ layer R t i ↔ Best R x t i := by simp [layer]

omit [DecidableEq V] in
theorem in_preds : x ∈ preds R y ↔ R x y := by simp [preds]

omit [DecidableEq V] in
theorem start (R : Rel V) (t : V) : layer R t 0 = {t} := by
  ext x
  rw [in_layer,mem_singleton]
  constructor
  · intro h; cases h.1; rfl
  · rintro rfl; exact ⟨.nil _,fun _ _ => Nat.zero_le _⟩

omit [DecidableEq V] in
theorem unique (h : x ∈ layer R t i) (h' : x ∈ layer R t j) : i = j :=
  le_antisymm ((in_layer.mp h).2 (in_layer.mp h').1) ((in_layer.mp h').2 (in_layer.mp h).1)

theorem next (R : Rel V) (t : V) (i : ℕ) :
    layer R t (i+1) = (layer R t i).biUnion (preds R) \
      (range (i+1)).biUnion (layer R t) := by
  ext x
  rw [in_layer,mem_sdiff,mem_biUnion]
  constructor
  · intro h
    obtain ⟨_,y,he,q⟩ := best_tail h
    refine ⟨⟨y,in_layer.mpr q,in_preds.mpr he⟩,?_⟩
    intro hm
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hm
    exact (mem_range.mp hj).not_ge (h.2 (in_layer.mp hx).1)
  · rintro ⟨⟨y,hy,he⟩,hn⟩
    refine ⟨.step (in_preds.mp he) (in_layer.mp hy).1,?_⟩
    intro j q
    obtain ⟨a,ha,r⟩ := shortest q
    by_contra! bad
    exact hn (mem_biUnion.mpr ⟨a,mem_range.mpr (ha.trans_lt bad),in_layer.mpr r⟩)

omit [DecidableEq V] in
theorem nonempty_lower (h : x ∈ layer R t i) (hj : j ≤ i) : (layer R t j).Nonempty := by
  induction i generalizing x with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨x,h⟩
  | succ i ih =>
    by_cases he : j = i+1
    · subst j; exact ⟨x,h⟩
    obtain ⟨_,y,_,q⟩ := best_tail (in_layer.mp h)
    exact ih (in_layer.mpr q) (by omega)

omit [DecidableEq V] in
theorem depth (h : x ∈ layer R t i) : i < Fintype.card V := by
  choose z hz using fun j : Fin (i+1) => nonempty_lower h (show j.val ≤ i by omega)
  have eq : Function.Injective z := by
    intro a b hab
    exact Fin.ext (unique (hz a) (hab.symm ▸ hz b))
  change i+1 ≤ Fintype.card V
  simpa using Fintype.card_le_of_injective z eq

/-- Pick one witness during the incoming-edge scan that first discovers x. -/
noncomputable def hop (R : Rel V) (t x : V) : V := by
  classical
  exact if h : ∃ y i, R x y ∧ y ∈ layer R t i ∧ x ∈ layer R t (i+1)
    then h.choose else t

omit [DecidableEq V] in
theorem hop_step (p : Best R x t (i+1)) : R x (hop R t x) ∧ Best R (hop R t x) t i := by
  classical
  obtain ⟨_,y,he,q⟩ := best_tail p
  have h : ∃ y i, R x y ∧ y ∈ layer R t i ∧ x ∈ layer R t (i+1) :=
    ⟨y,i,he,in_layer.mpr q,in_layer.mpr p⟩
  unfold hop; rw [dite_eq_left h]
  obtain ⟨j,hj,hr,hx⟩ := h.choose_spec
  have eq := unique hx (in_layer.mpr p)
  obtain rfl := Nat.succ.inj eq
  exact ⟨hj,in_layer.mp hr⟩

def Trail (R : Rel V) (s t : V) (U : Finset V) : Prop :=
  Spine R s t U ∧
    (∀ x ∈ U, ∃ i, x ∈ layer R t (i+1)) ∧
    (∀ x ∈ U, hop R t x ∈ insert t U) ∧
    (∀ x ∈ U, x = s ∨ ∃ z ∈ U, hop R t z = x)

omit [Fintype V] [DecidableEq V] in
theorem zero_eq (p : Path R x y 0) : x = y := by cases p; rfl

theorem branch (p : Best R s t i) : ∃ U, Trail R s t U ∧ ∀ x ∈ U, ∃ j ≤ i, x ∈ layer R t j := by
  classical
  induction i generalizing s with
  | zero =>
    cases p.1
    refine ⟨∅,⟨⟨by simp,by simp,by simp [Near],?_⟩,by simp⟩,by simp⟩
    exact fun _ _ _ _ => ⟨0,Nat.zero_le _,.nil _,Or.inl rfl⟩
  | succ i ih =>
    let y := hop R t s
    obtain ⟨he,q⟩ := hop_step p
    obtain ⟨U,⟨⟨ht,hy,hnear,huse⟩,lev,succ,pre⟩,high⟩ := ih q
    have hs := (best_tail p).1
    have hy' : y ∈ insert t U := by
      by_cases h : y = t
      · exact mem_insert.mpr (.inl h)
      cases i with
      | zero => exact (h (zero_eq q.1)).elim
      | succ i => exact mem_insert_of_mem (hy _ q.1 h)
    refine ⟨insert s U,⟨⟨by simp [ht,Ne.symm hs],fun _ _ _ => mem_insert_self _ _,?_,?_⟩,?_,?_,?_⟩,?_⟩
    · intro L
      by_cases h : i+1 ≤ L
      · have sub : U ⊆ Near R t i U := fun x hx => by
          obtain ⟨j,hj,hx'⟩ := high x hx
          exact mem_filter.mpr ⟨hx,j,hj,(in_layer.mp hx').1⟩
        have hu := (card_le_card sub).trans (hnear i)
        exact (card_filter_le _ _).trans ((card_insert_le _ _).trans (by omega))
      · have sub : Near R t L (insert s U) ⊆ Near R t L U := by
          intro x hx
          obtain ⟨h1,b,h2,r⟩ := mem_filter.mp hx
          rcases mem_insert.mp h1 with rfl|hu
          · have := p.2 r; omega
          · exact mem_filter.mpr ⟨hu,b,h2,r⟩
        exact (card_le_card sub).trans (hnear L)
    · intro Q incl d r
      have eq := incl (mem_insert_self _ _) (insert_subset_insert _ (subset_insert _ _) hy') he
      obtain ⟨b,hb,l,hr⟩ := huse Q (fun _ _ hx hz h => incl (mem_insert_of_mem hx)
        (insert_subset_insert _ (subset_insert _ _) hz) h) i q.1
      refine ⟨b+1,(Nat.succ_le_succ hb).trans (p.2 r),.step eq l,.inr ?_⟩
      rcases hr with h0|⟨z,hz,rz,ht',ht''⟩
      · subst b
        have ht' := zero_eq l
        unfold y at eq
        rw [ht'] at eq he
        exact ⟨_,mem_insert_self _ _,.nil _,eq,he⟩
      · have ha : 0 < b := by
          by_contra! h
          have h0 : b = 0 := by omega
          subst b
          have hzt : z = t := (zero_eq rz).symm.trans (zero_eq l)
          exact ht (hzt ▸ hz)
        refine ⟨z,mem_insert_of_mem hz,?_,ht',ht''⟩
        simpa [Nat.sub_add_cancel ha] using Path.step eq rz
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact ⟨i,in_layer.mpr p⟩
      · exact lev x h
    · intro x hx
      apply insert_subset_insert _ (subset_insert _ _)
      rcases mem_insert.mp hx with rfl|h
      · exact hy'
      exact succ x h
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact .inl rfl
      rcases pre x h with rfl|⟨z,hz,h⟩
      · exact .inr ⟨_,mem_insert_self _ _,rfl⟩
      exact .inr ⟨_,mem_insert_of_mem hz,h⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact ⟨_,le_rfl,in_layer.mpr p⟩
      obtain ⟨j,hj,hx⟩ := high x h
      exact ⟨j,by omega,hx⟩

theorem trail (R : Rel V) (s t : V) : ∃ U, Trail R s t U := by
  by_cases h : ∃ d, Path R s t d
  · obtain ⟨_,r⟩ := h
    obtain ⟨_,_,p⟩ := shortest r
    obtain ⟨U,hU,_⟩ := branch p
    exact ⟨U,hU⟩
  · exact ⟨∅,⟨by simp,fun _ p _ => (h ⟨_,p⟩).elim,by simp [Near],
      fun _ _ _ p => (h ⟨_,p⟩).elim⟩,by simp⟩

noncomputable def support (R : Rel V) (S : Finset V) (t : V) :=
  S.biUnion fun s => (trail R s t).choose

variable {S : Finset V}

theorem correct (R : Rel V) (S : Finset V) (t : V) : Plan R S t (support R S t) := by
  classical
  let U := fun s => (trail R s t).choose
  have hu (s) : Spine R s t (U s) := (trail R s t).choose_spec.1
  refine ⟨?_,?_,fun s hs => ⟨_,subset_biUnion_of_mem U hs,hu s⟩⟩
  · intro h
    obtain ⟨s,_,ht⟩ := mem_biUnion.mp h
    exact (hu s).1 ht
  intro L
  have sub : Near R t L (support R S t) ⊆ S.biUnion (fun s => Near R t L (U s)) := by
    intro x hx
    obtain ⟨h,p⟩ := mem_filter.mp hx
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hx,p⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => (hu i).2.2.1 L))

noncomputable def marked (R : Rel V) (S : Finset V) (t : V) (i : ℕ) :=
  support R S t ∩ layer R t i

/-- Reverse propagation after the incoming scan. Each marked vertex
in the next layer sends one mark to its chosen parent. -/
theorem propagate (R : Rel V) (S : Finset V) (t : V) (i : ℕ) :
    marked R S t (i+1) = (S ∩ layer R t (i+1)) ∪ (marked R S t (i+2)).image (hop R t) := by
  ext x
  constructor
  · intro h
    obtain ⟨hx,lev⟩ := mem_inter.mp h
    obtain ⟨s,hs,hu⟩ := mem_biUnion.mp hx
    have tr := (trail R s t).choose_spec
    rcases tr.2.2.2 x hu with rfl|⟨z,hz,he⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hs,lev⟩)
    obtain ⟨j,hj⟩ := tr.2.1 z hz
    have hv := in_layer.mpr (hop_step (in_layer.mp hj)).2
    rw [he] at hv
    obtain rfl := unique hv lev
    exact mem_union_right _ (mem_image.mpr ⟨z,mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨s,hs,hz⟩,hj⟩,he⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨hs,hx⟩ := mem_inter.mp h
      have p := in_layer.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hs,(trail R x t).choose_spec.1.2.1 i p.1
        (best_tail p).1⟩,hx⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hj⟩ := mem_inter.mp hy
    obtain ⟨s,hs,hz⟩ := mem_biUnion.mp hu
    have tr := (trail R s t).choose_spec
    have q := (hop_step (in_layer.mp hj)).2
    have hhop := (mem_insert.mp (tr.2.2.1 y hz)).resolve_left (best_tail q).1
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,hs,hhop⟩,in_layer.mpr q⟩

theorem read_near (R : Rel V) (S : Finset V) (t : V) (L : ℕ) :
    Near R t L (support R S t) = (range (min L (Fintype.card V) + 1)).biUnion (marked R S t) := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨hs,d,hd,r⟩ := mem_filter.mp h
    obtain ⟨a,ha,p⟩ := shortest r
    have he := in_layer.mpr p
    have := depth he
    exact mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_inter.mpr ⟨hs,he⟩⟩
  · intro h
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
    obtain ⟨hs,hx⟩ := mem_inter.mp he
    have := mem_range.mp ha
    exact mem_filter.mpr ⟨hs,a,by omega,(in_layer.mp hx).1⟩

end VeryFaulty.Source.BFS
