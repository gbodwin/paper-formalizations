import RestoreQuota
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def clear (R : Graph V) (e : V × V) := (R.erase e).erase e.swap

omit [Fintype V] in
theorem cut {R : Graph V} (h : Single R) (e : V × V) :
    clear R e ⊆ R ∧ edits R (clear R e) ≤ 1 := by
  have sub : clear R e ⊆ R := (erase_subset ..).trans (erase_subset ..)
  refine ⟨sub,?_⟩
  rw [edits,sdiff_eq_empty_iff_subset.mpr sub,card_empty,Nat.add_zero]
  apply card_le_one.mpr
  intro a u b v
  obtain ⟨x,y⟩ := e
  have q : (x,y) ∈ R → (y,x) ∉ R := fun m => h m
  simp only [mem_sdiff,clear,Prod.swap,mem_erase] at u v
  grind

theorem clear_good {G R : Graph V} {d : ℕ} (h : Good d G R) (e : V × V) :
    Good d (flip G e) (clear R e) := by
  have sub := (cut h.1 e).1
  refine ⟨fun _ _ m n => h.1 (sub m) (sub n),?_,?_⟩
  · intro a b m
    have old := h.2.1 (Sub.of_subset sub m)
    obtain ⟨x,y⟩ := e
    simp only [Adj,clear,mem_erase,Prod.swap,flip_mem,Prod.mk.injEq] at m old ⊢
    grind
  · intro a
    exact (card_le_card fun b m => mem_filter.mpr
      ⟨mem_univ _,sub (mem_filter.mp m).2⟩).trans (h.2.2 a)

theorem gap {G R : Graph V} {d : ℕ} (h : Paid d G R) (u v : V)
    (e : V × V) (he : e=(u,v) ∨ e=(v,u)) :
    min d (nbr (flip G e) u).card ≤ (nbr (clear R e) u).card+1 := by
  have far (w : V) (ne : w ≠ v) :
      (w ∈ nbr (flip G e) u ↔ w ∈ nbr G u) ∧ (w ∈ nbr R u → w ∈ nbr (clear R e) u) := by
    rcases he with rfl|rfl <;>
      simp only [mem_nbr,Adj,flip_mem,clear,Prod.swap,mem_erase,Prod.mk.injEq] <;> grind
  have q := h.2 u
  unfold Due at q
  have bound := card_insert_le v (nbr (clear R e) u)
  by_cases b : d ≤ (nbr R u).card
  · have incl : nbr R u ⊆ insert v (nbr (clear R e) u) := by
      intro w m;exact mem_insert.mpr (or_iff_not_imp_left.mpr fun t => (far w t).2 m)
    exact (min_le_left ..).trans (b.trans ((card_le_card incl).trans bound))
  · have eq : nbr R u = nbr G u := eq_of_subset_of_card_le
      (fun _ m => mem_nbr.mpr (h.1.2.1 (mem_nbr.mp m))) (by omega)
    have incl : nbr (flip G e) u ⊆ insert v (nbr (clear R e) u) := by
      intro w m
      apply mem_insert.mpr
      apply or_iff_not_imp_left.mpr
      intro t
      exact (far w t).2 (eq.symm ▸ (far w t).1.mp m)
    exact (min_le_right ..).trans ((card_le_card incl).trans bound)

def settle (d : ℕ) (G R : Graph V) (e : V × V) :=
  let T := flip G e
  fill d T (fill d T (clear R e) e.1) e.2

theorem settle_ok {G R : Graph V} {d : ℕ} (h : Paid d G R)
    (e : V × V) (simple : Single (flip G e)) :
    Paid d (flip G e) (settle d G R e) ∧ edits R (settle d G R e) ≤ 3 := by
  obtain ⟨u,v⟩ := e
  let a := (u,v)
  let w := fill d (flip G a) (clear R a) u
  obtain ⟨p,s,l,b⟩ := pay simple (clear_good h.1 a) u (gap h u v a (.inl rfl))
  obtain ⟨f,t,k,c⟩ := pay simple p v ((gap h v u a (.inr rfl)).trans
    (Nat.succ_le_succ (grows s v)))
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x
    by_cases y : x=u
    · subst x;exact le_trans b (grows t u)
    by_cases z : x=v
    · subst x;exact c
    have eg : nbr (flip G (u,v)) x = nbr G x := by
      ext; simp [nbr,flip_mem,y,z]
    have er : nbr (clear R (u,v)) x = nbr R x := by
      ext; simp [nbr,clear,y,z]
    unfold Due
    rw [eg]
    apply le_trans _ (grows (s.trans t) x)
    unfold a
    rw [er]
    exact h.2 x
  · apply (edits_tri _ (clear R a) _).trans
    apply (Nat.add_le_add (cut h.1.1 a).2 (edits_tri _ w _)).trans
    exact Nat.add_le_add le_rfl (Nat.add_le_add l k)
end DynamicSpanners.Restore
