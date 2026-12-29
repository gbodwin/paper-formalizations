import EpicFail.Average
noncomputable section
namespace EpicFail.LongLegs
open EpicFail.Odd EpicFail.Search
variable {U : Type} [DecidableEq U] [Fintype U]
  {H : Edges U} {D F : Finset U} {u : U} {m b q : ℕ}

/-- All possible simple extensions that avoid F, recorded after the start. -/
def grow (H : Edges U) (u : U) (F : Finset U) : ℕ → Finset (List U)
  | 0 => {[]}
  | j+1 => (nbr H u \ F).biUnion fun v =>
    (grow H v (insert v F) j).image (List.cons v)

theorem valid {l : List U} (h : l ∈ grow H u F m) (hu : u ∈ F) :
    l.length = m ∧ Within H u l ∧ (u::l).Nodup ∧ ∀ v ∈ l, v ∉ F := by
  induction m generalizing u F l with
  | zero => simp [grow] at h; simp [h,Within,edges]
  | succ m ih =>
    rw [grow] at h
    obtain ⟨v,hv,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨len,inc,nd,no⟩ := ih ht (Finset.mem_insert_self ..)
    obtain ⟨a,ne⟩ := Finset.mem_sdiff.mp hv
    have out : ∀ w ∈ v::t, w ∉ F := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|h
      · exact ne
      · exact fun he => no w h (Finset.mem_insert_of_mem he)
    refine ⟨by simp [len],?_,List.nodup_cons.mpr ⟨fun hx => out _ hx hu,nd⟩,out⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact (Finset.mem_filter.mp a).2
    · exact inc _ he

theorem many (regular : ∀ x ∈ D, (nbr H x).card = q)
    (closed : ∀ x ∈ D, ∀ y ∈ nbr H x, y ∈ D) (start : u ∈ D)
    (room : F.card + m + b ≤ q+1) : b^m ≤ (grow H u F m).card := by
  induction m generalizing F u with
  | zero => simp [grow]
  | succ m ih =>
    let S := nbr H u \ F
    let A := fun v => (grow H v (insert v F) m).image (List.cons v)
    have size : b ≤ S.card := by
      have h : (nbr H u).card ≤ S.card + F.card := Finset.card_le_card_sdiff_add_card
      rw [regular _ start] at h
      omega
    have dis : (↑S : Set U).PairwiseDisjoint A := by
      intro x _ y _ ne
      apply Finset.disjoint_left.mpr
      intro l hx hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c,_,eq⟩ := Finset.mem_image.mp hy
      exact ne (List.cons.inj eq).1.symm
    rw [grow,Finset.card_biUnion dis,pow_succ,mul_comm]
    refine (Nat.mul_le_mul_right _ size).trans ?_
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v hv
    unfold A
    rw [Finset.card_image_of_injective _ (by intro a c h; exact (List.cons.inj h).2)]
    exact ih (closed u start v (Finset.mem_sdiff.mp hv).1)
      (by have := Finset.card_insert_le v F; omega)

/-- The statement uses actual simple paths. We impose both the literal
non-subpath condition (even on reversal) and the predicate counted by mean_legs. -/
structure Pair (H : Edges U) (s t : U) (m : ℕ) (p : List U × List U) : Prop where
  first : Path H s s p.1
  second : Path H t s p.2
  diverge : Diverge H ∅ s t 0 m p.1 p.2
  forward : ¬ (t::p.2) <:+: (s::p.1)
  backward : ¬ (t::p.2).reverse <:+: (s::p.1)

omit [Fintype U] in
theorem pair {s t : U} {l : List U} (len : l.length = m) (pos : 0 < m)
    (h : Path H t s l) : Pair H s t m ([],l) := by
  have a : Within H s [] := by simp [Within,edges]
  refine ⟨⟨a,rfl,by simp⟩,h,⟨rfl,len,h.finish.symm,by simp,trivial,a,h.inc,?_⟩,?_,?_⟩
  all_goals
    intro bad
    have := bad.length_le
    simp [len] at this
    omega

theorem packed (regular : ∀ x ∈ D, (nbr H x).card = q)
    (closed : ∀ x ∈ D, ∀ y ∈ nbr H x, y ∈ D)
    (t : U) (start : t ∈ D) (room : m+b ≤ q) (pos : 0 < m) :
    ∃ s ∈ D, ∃ P : Finset (List U × List U),
      (∀ p ∈ P, Pair H s t m p) ∧ b^m ≤ D.card * P.card := by
  let A := grow H t {t} m
  let endAt := fun l : List U => l.getLastD t
  have dense : b^m ≤ A.card := many regular closed start (by simp; omega)
  have stays : ∀ x l, x ∈ D → Within H x l → l.getLastD x ∈ D := by
    intro x l
    induction l generalizing x with
    | nil => exact fun hx _ => hx
    | cons y l ih =>
      intro hx h
      rw [List.getLastD_cons]
      exact ih y (closed x hx y (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h _ (List.mem_cons_self ..)⟩))
        (fun e he => h _ (List.mem_cons_of_mem _ he))
  have maps : Set.MapsTo endAt ↑A ↑D := fun _ hl =>
    stays _ _ start (valid hl (Finset.mem_singleton_self _)).2.1
  let fiber := fun y => A.filter fun l => endAt l = y
  obtain ⟨s,hs,best⟩ := Finset.exists_max_image D (fun y => (fiber y).card) ⟨t,start⟩
  refine ⟨s,hs,(fiber s).image (fun l => ([],l)),?_,?_⟩
  · intro p hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp hl
    obtain ⟨len,inc,nd,_⟩ := valid ha (Finset.mem_singleton_self _)
    exact pair len pos ⟨inc,he,nd⟩
  · rw [Finset.card_image_of_injective _ (by intro a c h; exact (Prod.mk.inj h).2)]
    refine dense.trans ?_
    rw [Finset.card_eq_sum_card_fiberwise maps]
    exact Finset.sum_le_card_nsmul D (fun y => (fiber y).card) _ best

end EpicFail.LongLegs
