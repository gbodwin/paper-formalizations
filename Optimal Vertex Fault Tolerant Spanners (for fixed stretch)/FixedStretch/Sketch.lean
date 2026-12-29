import FixedStretch.Grouping

namespace FixedStretch.Grouping
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {t q f : ℕ}

abbrev Labels (V : Type) (t q : ℕ) := V → Fin t → Option (Fin q)
abbrev Point (V : Type) (t : ℕ) := V × Fin t

def Good (H : SimpleGraph (Point V t)) (f : ℕ) (c : Labels V t q) : Prop :=
  ∀ u : V,
    (∀ i j b, c u i = some b → c u j = some b → Near H f (u,i) (u,j)) ∧
    ∀ S : Finset (Fin t), (∀ i ∈ S, c u i = none) →
      (∀ i ∈ S, ∀ j ∈ S, Near H f (u,i) (u,j)) → S.card ≤ q

omit [DecidableEq V] in
theorem labels (H : SimpleGraph (Point V t)) (f : ℕ) (ht : t ≤ q*q) :
    ∃ c : Labels V t q, Good H f c := by
  have h := fun u : V => partition (fun i j : Fin t => Near H f (u,i) (u,j))
    q q univ (by simpa using ht)
  choose c hc using h
  exact ⟨c,fun u => ⟨fun i j => (hc u).1 i (mem_univ i) j (mem_univ j),
    fun S => (hc u).2 S (subset_univ S)⟩⟩

noncomputable def thin (H : SimpleGraph (Point V t)) (f : ℕ) (u : V) (i j : Fin t) :=
  if Near H f (u,i) (u,j) then ∅ else joint H (u,i) (u,j)

omit [DecidableEq V] in
theorem thin_card (H : SimpleGraph (Point V t)) (f : ℕ) (u : V) (i j : Fin t) :
    (thin H f u i j).card ≤ 2*f := by
  unfold thin
  split
  · simp
  · exact le_of_not_gt (by assumption : ¬ Near H f (u,i) (u,j))

noncomputable def singletons (H : SimpleGraph (Point V t)) (f : ℕ)
    (c : Labels V t q) (u : V) (y : Point V t) :=
  univ.filter fun i : Fin t => c u i = none ∧ H.Adj (u,i) y ∧
    ∀ j : Fin t, H.Adj (u,j) y → Near H f (u,i) (u,j)

omit [DecidableEq V] in
theorem singles_card {H : SimpleGraph (Point V t)} {c : Labels V t q}
    (hc : Good H f c) (u : V) (y : Point V t) :
    (singletons H f c u y).card ≤ q :=
  (hc u).2 _ (fun _ hi => (mem_filter.mp hi).2.1)
    (fun _ hi j hj => (mem_filter.mp hi).2.2.2 j (mem_filter.mp hj).2.2.1)

noncomputable def group (H : SimpleGraph (Point V t)) (c : Labels V t q)
    (u : V) (y : Point V t) (b : Fin q) :=
  univ.filter fun i : Fin t => c u i = some b ∧ H.Adj (u,i) y

noncomputable def count (H : SimpleGraph (Point V t)) (c : Labels V t q)
    (u : V) (y : Point V t) (b : Fin q) : Fin (t+1) :=
  ⟨(group H c u y b).card,Nat.lt_succ_of_le (by
    simpa using (group H c u y b).card_le_univ)⟩

abbrev Sketch (G : SimpleGraph V) (t q f : ℕ) :=
  Labels V t q ×
  (V → Fin t → Fin t → Fin (2*f) → Option (Point V t)) ×
  (G.Dart → Fin t → (Fin q → Option (Fin t)) × (Fin q → Fin (t+1)))

noncomputable def sketch (G : SimpleGraph V) (f : ℕ)
    (H : SimpleGraph (Point V t)) (c : Labels V t q) : Sketch G t q f :=
  (c,fun u i j => pack (2*f) (thin H f u i j),
    fun d j => (pack q (singletons H f c d.fst (d.snd,j)),count H c d.fst (d.snd,j)))

/- All failed labels belong to both inputs. A surviving group entry
in one input forces a surviving group entry in the other. -/
omit [Fintype V] [DecidableEq V] in
theorem survive {H K : SimpleGraph (Point V t)} {c : Labels V t q}
    {u : V} {y : Point V t} {b : Fin q} {i : Fin t} {D : Fault (Point V t)}
    (hd : Legal H .edge f D) (hi : i ∈ group H c u y b)
    (hs : s((u,i),y) ∉ D.links)
    (he : (group H c u y b).card = (group K c u y b).card) :
    ∃ j ∈ group K c u y b, s((u,j),y) ∉ D.links := by
  by_contra! h
  have hsub : group K c u y b ⊆ group H c u y b := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1,
      (mem_edgeSet H).mp (hd.2.2 _ (h j hj))⟩
  have heq := eq_of_subset_of_card_le hsub he.le
  exact hs (h i (heq.symm ▸ hi))

theorem replace_edge {G : SimpleGraph V}
    {H K : SimpleGraph (Point V t)} {c c' : Labels V t q}
    (hg : H ≤ blow G t) (hc : Good H f c) (hc' : Good K f c')
    (he : sketch G f H c = sketch G f K c')
    (D : Fault (Point V t)) (hd : Legal H .edge f D)
    {x y : Point V t} (hxy : (H.deleteEdges D.links).Adj x y) :
    ∃ p : (K.deleteEdges D.links).Walk x y, p.length ≤ 3 := by
  have hec : c = c' := congrArg Prod.fst he
  subst c'
  obtain ⟨hab,hs⟩ := deleteEdges_adj.mp hxy
  rcases x with ⟨u,i⟩
  rcases y with ⟨v,j⟩
  let d : G.Dart := ⟨(u,v),hg hab⟩
  have he' := congrArg (fun z : Sketch G t q f => z.2.2 d j) he
  cases hci : c u i with
  | some b =>
    have ec : count H c u (v,j) b = count K c u (v,j) b :=
      congrFun (congrArg Prod.snd he') b
    obtain ⟨z,hz,hf⟩ := survive (u := u) (y := (v,j)) (b := b) hd
      (mem_filter.mpr ⟨mem_univ i,hci,hab⟩) hs (congrArg Fin.val ec)
    obtain ⟨hz₁,hz₂⟩ := (mem_filter.mp hz).2
    obtain ⟨p,hp⟩ := near_walk ((hc' u).1 i z b hci hz₁) D.links hd.2.1
    have hzy : (K.deleteEdges D.links).Adj (u,z) (v,j) := deleteEdges_adj.mpr ⟨hz₂,hf⟩
    exact ⟨p.append hzy.toWalk,by simp [hp,Adj.toWalk]⟩
  | none =>
    suffices h : K.Adj (u,i) (v,j) from
      ⟨(deleteEdges_adj.mpr ⟨h,hs⟩).toWalk,by simp [Adj.toWalk]⟩
    by_cases hall : ∀ z : Fin t, H.Adj (u,z) (v,j) → Near H f (u,i) (u,z)
    · have heq := pack_inj (singles_card hc u (v,j)) (singles_card hc' u (v,j))
        (congrArg Prod.fst he')
      have hi : i ∈ singletons H f c u (v,j) :=
        mem_filter.mpr ⟨mem_univ i,hci,hab,hall⟩
      rw [heq] at hi
      exact (mem_filter.mp hi).2.2.1
    push Not at hall
    obtain ⟨z,hz,hn⟩ := hall
    have heq := pack_inj (thin_card H f u i z) (thin_card K f u i z)
      (congrArg (fun a : Sketch G t q f => a.2.1 u i z) he)
    have hm : (v,j) ∈ thin H f u i z := by
      rw [thin,ite_eq_right hn]
      exact mem_filter.mpr ⟨mem_univ _,hab,hz⟩
    rw [heq,thin] at hm
    split at hm
    · simp at hm
    · exact (mem_filter.mp hm).2.1

end FixedStretch.Grouping
