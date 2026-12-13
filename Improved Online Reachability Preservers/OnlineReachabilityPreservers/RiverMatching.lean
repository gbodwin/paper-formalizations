import OnlineReachabilityPreservers.RiverUnmarked

/-! Either the first labels can be chosen safely, or many mutually
disjoint pairs force a particular first step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

def Matching {I : Type*} [DecidableEq I] (r : I → I → Prop)
    (s a : Finset I) (f : I → I) : Prop :=
  a ⊆ s ∧ a.image f ⊆ s ∧ Set.InjOn f a ∧ Disjoint a (a.image f) ∧ ∀ i ∈ a, r i (f i)

theorem match_or_keep {I : Type*} [DecidableEq I] (r : I → I → Prop) (s : Finset I) :
    ∃ a f, Matching r s a f ∧ ∃ u ⊆ s, s.card ≤ u.card + 2*a.card ∧
      ∀ i ∈ u, ∀ j ∈ u, j ≠ i → ¬r i j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases ok : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ¬r i j
  · exact ⟨∅,id,by simp [Matching],s,Subset.rfl,by simp,ok⟩
  push Not at ok
  obtain ⟨i,hi,j,hj,ne,edge⟩ := ok
  let t := (s.erase i).erase j
  have less : t ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hi)
  obtain ⟨a,f,⟨sub,toPart,inj,apart,yes⟩,u,keep,size,safe⟩ := ih t less
  have ti : i ∉ t := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have tj : j ∉ t := notMem_erase _ _
  have off : i ∉ a := fun h => ti (sub h)
  have miss : j ∉ a.image f := fun h => tj (toPart h)
  let g (k) := if k = i then j else f k
  have old (k) (h : k ∈ a) : g k = f k := by simp [g,show k ≠ i from fun eq => off (eq ▸ h)]
  have fresh : g i = j := by simp [g]
  have target : (insert i a).image g = insert j (a.image f) := by
    rw [image_insert,fresh,image_congr old]
  refine ⟨insert i a,g,⟨insert_subset hi (sub.trans less.1),?_,?_,?_,?_⟩,
    u,keep.trans less.1,?_,safe⟩
  · rw [target]
    exact insert_subset hj (toPart.trans less.1)
  · intro x hx y hy eq
    rcases mem_insert.mp hx with rfl|xm <;> rcases mem_insert.mp hy with rfl|ym
    · rfl
    · rw [fresh,old _ ym] at eq
      exact (miss (eq.symm ▸ mem_image_of_mem f ym)).elim
    · rw [fresh,old _ xm] at eq
      exact (miss (eq ▸ mem_image_of_mem f xm)).elim
    · rw [old _ xm,old _ ym] at eq
      exact inj xm ym eq
  · rw [target]
    apply disjoint_left.mpr
    intro k left right
    rcases mem_insert.mp left with rfl|l <;> rcases mem_insert.mp right with rfl|u'
    · exact ne rfl
    · exact ti (toPart u')
    · exact tj (sub l)
    · exact disjoint_left.mp apart l u'
  · intro k m
    rcases mem_insert.mp m with rfl|k'
    · rw [fresh]; exact edge
    rw [old _ k']
    exact yes _ k'
  · have e : t.card = s.card-1-1 := by
      rw [show t = (s.erase i).erase j from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩),
        card_erase_of_mem hi]
    rw [card_insert_of_notMem off]
    omega

def Forced (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) (i P : Fin p) : Prop :=
  ∀ y B C D, EightReturn rows i x y B C D → (rows i).idxOf y/W < (rows i).idxOf x/W → B = P

theorem match_column (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) :
    ∃ a f, Matching (Forced rows W x) (column rows W x) a f ∧
      ∃ U ⊆ column rows W x, (column rows W x).card ≤ U.card + 2*a.card ∧ Enough rows W x U := by
  obtain ⟨a,f,matching,U,sub,size,ok⟩ := match_or_keep (Forced rows W x) (column rows W x)
  refine ⟨a,f,matching,U,sub,size,?_⟩
  intro i m P on ne
  specialize ok i m P on ne
  unfold Forced at ok
  push Not at ok
  exact ok

end OnlineReachabilityPreservers.River
