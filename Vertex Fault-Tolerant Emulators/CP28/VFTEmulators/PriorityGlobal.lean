import VFTEmulators.PriorityBlocks
namespace VFTEmulators.Online.Priority
open Finset
noncomputable section
variable {m d s : ℕ}

abbrev Global (s m : ℕ) :=
  (Fin s × Node m) ≃ Fin (Fintype.card (Fin s × Node m))

scoped instance finiteGlobal (s m : ℕ) : Fintype (Global s m) :=
  Fintype.ofInjective (fun p : Global s m => p.toFun) (by
    intro p q h; apply Equiv.ext; intro x; exact congrFun h x)

def lower (σ : Global s m) (j : Fin s) (x : Node m) :=
  univ.filter fun y => σ (j,y) < σ (j,x)

theorem proper (σ : Global s m) (j : Fin s) (x : Node m) :
    (lower σ j x).card < Fintype.card (Node m) := by
  rw [← card_univ]
  apply card_lt_card
  apply (ssubset_iff_of_subset (subset_univ _)).mpr
  exact ⟨x,mem_univ _,by simp [lower]⟩

theorem increasing (σ : Global s m) (j : Fin s) (x y : Node m)
    (lt : σ (j,x) < σ (j,y)) : (lower σ j x).card < (lower σ j y).card := by
  have sub : lower σ j x ⊆ lower σ j y :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp h).2).trans lt⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,lt⟩,by simp [lower]⟩)

def restrict (σ : Global s m) (j : Fin s) : Order m :=
  Equiv.ofBijective (fun x => ⟨(lower σ j x).card,proper σ j x⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp⟩
    intro x y h
    have eq : (lower σ j x).card = (lower σ j y).card := congrArg Fin.val h
    rcases lt_trichotomy (σ (j,x)) (σ (j,y)) with lt|e|gt
    · exact ((increasing σ j x y lt).ne eq).elim
    · exact (Prod.mk.inj (σ.injective e)).2
    exact ((increasing σ j y x gt).ne eq.symm).elim)

theorem compare_rank (σ : Global s m) (j : Fin s) (x y : Node m) :
    restrict σ j x < restrict σ j y ↔ σ (j,x) < σ (j,y) := by
  change (lower σ j x).card < (lower σ j y).card ↔ _
  refine ⟨fun lt => ?_,increasing σ j x y⟩
  rcases lt_trichotomy (σ (j,x)) (σ (j,y)) with h|h|h
  · exact h
  · obtain rfl := (Prod.mk.inj (σ.injective h)).2
    exact (lt_irrefl _ lt).elim
  exact (lt.asymm (increasing σ j y x h)).elim

abbrev Grouped (s m d : ℕ) := Fin s → Experiment m d
abbrev World (s m d : ℕ) := Global s m × (Fin s → Tape m d)

def project (w : World s m d) : Grouped s m d := fun j => (restrict w.1 j,w.2 j)

/-- Reorder labels within each block while keeping the interleaving. -/
def relabel (p q : Grouped s m d) : Equiv.Perm (Fin s × Node m) where
  toFun x := (x.1,(p x.1).1.symm ((q x.1).1 x.2))
  invFun x := (x.1,(q x.1).1.symm ((p x.1).1 x.2))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def move (p q : Grouped s m d) (w : World s m d) : World s m d :=
  ⟨(relabel p q).trans w.1,fun j => (q j).2⟩

theorem moved (p q : Grouped s m d) (w : World s m d) (hw : project w = p) :
    project (move p q w) = q := by
  subst p
  funext j
  refine Prod.ext ?_ rfl
  change restrict (move (project w) q w).1 j = (q j).1
  apply Equiv.ext
  intro x
  let y := (restrict w.1 j).symm ((q j).1 x)
  have eq : (lower (move (project w) q w).1 j x).card = (lower w.1 j y).card := by
    apply card_bij' (fun i _ => (restrict w.1 j).symm ((q j).1 i))
      (fun i _ => (q j).1.symm (restrict w.1 j i))
    · intro i h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro i h
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change w.1 (j,(restrict w.1 j).symm ((q j).1 ((q j).1.symm (restrict w.1 j i)))) <
        w.1 (j,y)
      simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (mem_filter.mp h).2
    · intro i _; simp
    · intro i _; simp
  exact (Fin.ext eq : restrict (move (project w) q w).1 j x = restrict w.1 j y).trans (Equiv.apply_symm_apply _ _)

theorem back (p q : Grouped s m d) (w : World s m d) (hw : project w = p) :
    move q p (move p q w) = w := by
  subst p
  refine Prod.ext ?_ rfl
  apply Equiv.ext
  intro x
  simp [move,relabel]

open scoped Classical in
theorem equal_fibers (p q : Grouped s m d) :
    (univ.filter fun w => project w = p).card = (univ.filter fun w => project w = q).card := by
  apply card_bij' (fun w _ => move p q w) (fun w _ => move q p w)
  · intro w h; exact mem_filter.mpr ⟨mem_univ _,moved p q w (mem_filter.mp h).2⟩
  · intro w h; exact mem_filter.mpr ⟨mem_univ _,moved q p w (mem_filter.mp h).2⟩
  · intro w h; exact back p q w (mem_filter.mp h).2
  · intro w h; exact back q p w (mem_filter.mp h).2

end
end VFTEmulators.Online.Priority
