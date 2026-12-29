import GreedyShortcuts.ChainSubwalk

/-! Frozen references for the modified chain-cover algorithm. The base graph
and the priorities do not depend on the greedy edge set. -/
namespace GreedyShortcuts.ChainFixedReference

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainUnion ChainFirst
open ChainNormalization NormalizedReachability ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

abbrev baseGraph := augment T.G T.base

theorem base_reach_iff (s t : V) :
    Reachable (baseGraph T) s t ↔ Reachable T.G s t :=
  reachable_augment_iff T.G T.base (union_subset T.chains T.witnesses) s t

theorem base_acyclic : Acyclic (baseGraph T) :=
  acyclic_augment T.acyclic (union_subset T.chains T.witnesses)

private theorem forward_reachable {m K : ℕ} (W : PathWitness m K) {i j : Fin m}
    (hr : Reachable (fun u v => (u,v) ∈ W.edges) i j) : i ≤ j := by
  obtain ⟨p,hp⟩ := hr
  induction p with
  | nil => rfl
  | cons h p ih =>
    have hh := (allowed_cons _ h p).mp hp
    exact (W.forward _ hh.1).le.trans (ih hh.2)

theorem consecutive {c : I} {i j : Fin (T.chains c).length}
    (hadj : i.val + 1 = j.val) :
    baseGraph T ((T.chains c).node i) ((T.chains c).node j) := by
  let W := T.witnesses c
  obtain ⟨p,hp,_⟩ := W.short i j (by omega)
  rcases reachable_eq_or_predecessor ⟨p,hp⟩ with he | ⟨u,hu,huj,_⟩
  · have := congrArg Fin.val he
    omega
  · have hle := forward_reachable W hu
    have hlt : u < j := W.forward _ huj
    have he : u = i := Fin.ext (by omega)
    subst u
    exact Or.inr (local_subset T.chains T.witnesses c
      (DirectedMap.mem_edges _ W.edges huj))

def Preferred (u v : V) : Prop :=
  ∃ (c : I) (i j : Fin (T.chains c).length),
    i.val + 1 = j.val ∧ (T.chains c).node i = u ∧ (T.chains c).node j = v

theorem preferred_unique {u w v : V} (hu : Preferred T u v) (hw : Preferred T w v) :
    u = w := by
  obtain ⟨c,i,j,hij,hi,hj⟩ := hu
  obtain ⟨d,k,l,hkl,hk,hl⟩ := hw
  have hc := label_node T.chains T.disjoint c j
  have hd := label_node T.chains T.disjoint d l
  rw [hj] at hc
  rw [hl] at hd
  have hcd := Option.some.inj (hc.symm.trans hd)
  subst d
  have hjl := (T.chains c).injective (hj.trans hl.symm)
  subst l
  have hik : i = k := Fin.ext (by omega)
  subst k
  exact hi.symm.trans hk

structure Priorities where
  rank : V → V → ℕ
  injective : ∀ v, Function.Injective (rank v)
  first : ∀ {u v}, Preferred T u v → ∀ w, rank v u ≤ rank v w

noncomputable def priorities : Priorities T := by
  classical
  let index := (Fintype.equivFin V).toEmbedding
  refine ⟨fun v u => if Preferred T u v then 0 else (index u).val + 1, ?_, ?_⟩
  · intro v u w h
    by_cases hu : Preferred T u v <;> by_cases hw : Preferred T w v
    · exact preferred_unique T hu hw
    · simp [hu,hw] at h
    · simp [hu,hw] at h
    · simpa [hu, hw, index, Fin.val_inj] using h
  · intro u v h w
    simp [h]

variable (P : Priorities T)

/-- Each step is the top-priority eligible incoming arc for the original source. -/
def Ranked {s t : V} (p : DWalk s t) : Prop :=
  Allowed (baseGraph T) p ∧
  ∀ d ∈ p.darts, ∀ z, Reachable (baseGraph T) s z → baseGraph T z d.snd → z ≠ d.snd →
    P.rank d.snd d.fst ≤ P.rank d.snd z

theorem exists_ranked {s t : V} (h : Reachable (baseGraph T) s t) :
    ∃ p : DWalk s t, Ranked T P p := by
  classical
  refine (measure (fun v => (ancestors (baseGraph T) v).card)).wf.induction
    (C := fun v => Reachable (baseGraph T) s v → ∃ p : DWalk s v, Ranked T P p) t ?_ h
  intro v ih hv
  by_cases hsv : s = v
  · subst v
    exact ⟨.nil, by simp [Ranked]⟩
  rcases reachable_eq_or_predecessor hv with he | ⟨u,hu,huv,hu_ne⟩
  · exact (hsv he).elim
  let eligible := Finset.univ.filter (fun z => Reachable (baseGraph T) s z ∧ baseGraph T z v ∧ z ≠ v)
  have hn : eligible.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,huv,hu_ne⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image eligible (P.rank v) hn
  have hz' := (Finset.mem_filter.mp hz).2
  have hne : z ≠ v := hz'.2.2
  have hr := ancestor_card_lt (base_acyclic T) (reachable_edge hz'.2.1) hne
  obtain ⟨p,hp⟩ := ih z hr hz'.1
  have ha : (⊤ : SimpleGraph V).Adj z v := by simpa using hne
  refine ⟨p.concat ha,?_⟩
  rw [Walk.concat_eq_append]
  refine ⟨(allowed_append _ _ _).mpr ⟨hp.1,by simpa using hz'.2.1⟩,?_⟩
  intro d hd w hsw hwv hwn
  simp only [Walk.darts_append,Walk.darts_cons,Walk.darts_nil,List.mem_append,List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact hp.2 d hd w hsw hwv hwn
  · exact hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsw,hwv,hwn⟩)

theorem ranked_concat {s u t : V} {p : DWalk s u} {h : (⊤ : SimpleGraph V).Adj u t}
    (hp : Ranked T P (p.concat h)) :
    Ranked T P p ∧ baseGraph T u t ∧
      ∀ z, Reachable (baseGraph T) s z → baseGraph T z t → z ≠ t → P.rank t u ≤ P.rank t z := by
  rw [Walk.concat_eq_append] at hp
  have ha := (allowed_append _ _ _).mp hp.1
  refine ⟨⟨ha.1,?_⟩,((allowed_cons _ h .nil).mp ha.2).1,?_⟩
  · intro d hd
    exact hp.2 d (by simp [Walk.darts_append,hd])
  · intro z hs hz hne
    exact hp.2 ⟨(u,t),h⟩ (by simp [Walk.darts_append]) z hs hz hne

theorem ranked_unique {s t : V} (p q : DWalk s t)
    (hp : Ranked T P p) (hq : Ranked T P q) : p = q := by
  induction p using Walk.concatRec with
  | Hnil =>
    symm
    exact (Walk.length_eq_zero_iff.mp (base_acyclic T _ q hq.1)).eq_nil
  | @Hconcat s u t p h ih =>
    cases q using Walk.concatRec with
    | Hnil =>
      have hzero := base_acyclic T _ (p.concat h) hp.1
      simp at hzero
    | @Hconcat _ w _ q h' =>
      obtain ⟨hp,he,hmin⟩ := ranked_concat T P hp
      obtain ⟨hq,he',hmin'⟩ := ranked_concat T P hq
      have hu := hmin w ⟨q,hq.1⟩ he' (by simpa using h'.ne)
      have hw := hmin' u ⟨p,hp.1⟩ he (by simpa using h.ne)
      have heq : u = w := P.injective t (le_antisymm hu hw)
      subst w
      rw [ih q hp hq]

noncomputable def reference (s t : V) (hr : Reachable T.G s t) : DWalk s t :=
  Classical.choose (exists_ranked T P ((base_reach_iff T s t).mpr hr))

theorem reference_ranked (s t : V) (hr : Reachable T.G s t) :
    Ranked T P (reference T P s t hr) :=
  Classical.choose_spec (exists_ranked T P ((base_reach_iff T s t).mpr hr))

theorem ranked_subwalk {s t x y : V} {p : DWalk s t} (hp : Ranked T P p)
    {q : DWalk x y} (hq : q.IsSubwalk p) : Ranked T P q := by
  have ha := allowed_subwalk hp.1 hq
  obtain ⟨l,r,heq⟩ := hq
  subst p
  have hsx : Reachable (baseGraph T) s x :=
    ⟨l,((allowed_append _ _ _).mp ((allowed_append _ _ _).mp hp.1).1).1⟩
  refine ⟨ha,?_⟩
  intro d hd z hxz hz hne
  exact hp.2 d (by simp [Walk.darts_append,hd]) z (reachable_trans hsx hxz) hz hne

theorem reference_consistent {s t x y : V} (hr : Reachable T.G s t)
    (hxy : Reachable T.G x y) {q : DWalk x y}
    (hq : q.IsSubwalk (reference T P s t hr)) : q = reference T P x y hxy :=
  ranked_unique T P q _ (ranked_subwalk T P (reference_ranked T P s t hr) hq)
    (reference_ranked T P x y hxy)

theorem ranked_valid {s t : V} {p : DWalk s t} (hp : Ranked T P p) :
    Allowed (T.graph ∅ s) p := by
  classical
  intro d hd
  have hbase := hp.1 d hd
  refine ⟨by simpa [ChainDistance.Context.graph] using hbase,?_⟩
  by_cases hc : label T.chains d.snd = none
  · exact Or.inr (Or.inl hc)
  by_cases he : first T.chains s d.snd = d.snd
  · exact Or.inr (Or.inr he)
  have hsd := (base_reach_iff T s d.snd).mp
    ⟨p.takeUntil d.snd (p.dart_snd_mem_support_of_mem_darts hd),
      allowed_subwalk hp.1 (p.isSubwalk_takeUntil _)⟩
  have hf := first_spec T.chains T.disjoint s d.snd hsd hc
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (mem_of_label T.chains hc)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_of_label T.chains (hf.2.2.trans hc))
  have hij : i ≤ j := index_le_of_reachable T.acyclic (T.chains c) i j
    (by simpa only [hi,hj] using hf.2.1)
  have hlt : i < j := lt_of_le_of_ne hij (fun h => he (by rw [← hi, h, hj]))
  let k : Fin (T.chains c).length := ⟨j.val - 1, by omega⟩
  have hkj : k.val + 1 = j.val := by
    dsimp [k]
    omega
  let v := (T.chains c).node k
  have hvd : baseGraph T v d.snd := hj ▸ consecutive T (c := c) hkj
  have hne : v ≠ d.snd := by
    rw [← hj]
    intro h
    have hval := congrArg Fin.val ((T.chains c).injective h)
    omega
  have hfv : Reachable T.G (first T.chains s d.snd) v := by
    have hle : i ≤ k := by dsimp [k]; omega
    rw [← hi]
    rcases lt_or_eq_of_le hle with h | heq
    · exact (T.chains c).forward _ _ h
    · exact heq ▸ reachable_refl _ _
  have hm := hp.2 d hd v ((base_reach_iff T s v).mpr (reachable_trans hf.1 hfv)) hvd hne
  have hv : Preferred T v d.snd := ⟨c,k,j,hkj,rfl,hj⟩
  have hv' := P.first hv d.fst
  have hv_eq := P.injective d.snd (le_antisymm hm hv')
  exact Or.inl (by rw [hv_eq, show label T.chains v = some c from label_node T.chains T.disjoint c k, hc])

theorem reference_valid (s t : V) (hr : Reachable T.G s t) :
    Allowed (T.graph ∅ s) (reference T P s t hr) :=
  ranked_valid T P (reference_ranked T P s t hr)

end GreedyShortcuts.ChainFixedReference
