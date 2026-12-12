import OnlineReachabilityPreservers.FanSix

/-! At a fixed incidence choose one extremal failed extension.
Its witnesses obstruct every failed triangle on the same side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {i : I} {x y : V}

/-- Reading backwards interchanges the start and end tests. -/
def Side (rows : I → List V) (rev : Bool) (i : I) (x y : V) : Prop :=
  if rev then Before rows i y x else Before rows i x y

theorem Side.to_line {rev : Bool} (s : Side rows rev i x y) :
    x ∈ rows i ∧ y ∈ rows i ∧ x ≠ y := by
  cases rev
  · exact ⟨s.1,s.2.1,listBefore_ne s⟩
  exact ⟨s.2.1,s.1,(listBefore_ne s).symm⟩

/-- Viewed in the chosen direction, extend the comparison y → x
strictly to the left and close the extended comparison by two steps.
Both rows and both new vertices must avoid their respective sets. -/
def ExtendTurn (rows : I → List V) (t : ℕ) (rev : Bool) (i : I) (x y : V) : Prop :=
  ∀ (F : Finset I) (G : Finset V), F.card ≤ t → G.card ≤ t →
    ∃ j k u w, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ j ∉ F ∧ k ∉ F ∧ u ∉ G ∧ w ∉ G ∧
      Side rows rev j x u ∧ Side rows rev k u w ∧ Side rows rev i w y

private theorem extreme (A : Finset V) (has : A.Nonempty) (on : ∀ u ∈ A, u ∈ rows i)
    (rev : Bool) : ∃ w ∈ A, ∀ y ∈ A, y = w ∨ Side rows rev i y w := by
  cases rev
  · obtain ⟨w,m,maxi⟩ := exists_max_image A (rows i).idxOf has
    refine ⟨w,m,fun y hy => ?_⟩
    rcases (maxi y hy).eq_or_lt with e|lt
    · exact .inl ((List.idxOf_inj (on y hy)).mp e)
    exact .inr ⟨on y hy,on w m,lt⟩
  obtain ⟨w,m,mini⟩ := exists_min_image A (rows i).idxOf has
  refine ⟨w,m,fun y hy => ?_⟩
  rcases (mini y hy).eq_or_lt with e|lt
  · exact .inl ((List.idxOf_inj (on w m)).mp e).symm
  exact .inr ⟨on w m,on y hy,lt⟩

theorem one_side [DecidableEq I] (rows : I → List V) (i : I) (x : V) (t : ℕ) (rev : Bool) :
    ∃ R : Finset I, ∃ S : Finset V, i ∉ R ∧ x ∉ S ∧ R.card ≤ t ∧ S.card ≤ t+1 ∧
      ∀ ⦃j k y z⦄, j ≠ k → j ≠ i → k ≠ i →
        Side rows rev i y x → Side rows rev j x z → Side rows rev k z y →
        j ∉ R → k ∉ R → z ∉ S → y ∉ S → ExtendTurn rows t rev i x y := by
  classical
  let A := (rows i).toFinset.filter fun y => Side rows rev i y x ∧ ¬ ExtendTurn rows t rev i x y
  by_cases has : A.Nonempty
  · obtain ⟨w,m,best⟩ := extreme A has (rows := rows) (i := i)
      (fun _ e => List.mem_toFinset.mp (mem_filter.mp e).1) rev
    obtain ⟨edge,bad⟩ := (mem_filter.mp m).2
    unfold ExtendTurn at bad
    push Not at bad
    obtain ⟨F,G,small,low,stop⟩ := bad
    refine ⟨F.erase i,insert w (G.erase x),notMem_erase _ _,by simp [edge.to_line.2.2.symm],
      (card_le_card (erase_subset ..)).trans small,(card_insert_le ..).trans
        (Nat.succ_le_succ ((card_le_card (erase_subset ..)).trans low)),?_⟩
    intro j k y z jk ji ki yx xz zy joff koff zoff yoff
    by_contra fail
    have hy : y ∈ A := mem_filter.mpr ⟨List.mem_toFinset.mpr yx.to_line.1,yx,fail⟩
    have earlier := (best y hy).resolve_left (fun eq => yoff (mem_insert.mpr (.inl eq)))
    exact stop j k z y jk ji ki (fun h => joff (mem_erase.mpr ⟨ji,h⟩))
      (fun h => koff (mem_erase.mpr ⟨ki,h⟩))
      (fun h => zoff (mem_insert_of_mem (mem_erase.mpr ⟨xz.to_line.2.2.symm,h⟩)))
      (fun h => yoff (mem_insert_of_mem (mem_erase.mpr ⟨yx.to_line.2.2,h⟩))) xz zy earlier
  refine ⟨∅,∅,by simp,by simp,by simp,by simp,?_⟩
  intro j k y z _ _ _ yx _ _ _ _ _ _
  by_contra fail
  exact has ⟨y,mem_filter.mpr ⟨List.mem_toFinset.mpr yx.to_line.1,yx,fail⟩⟩

end OnlineReachabilityPreservers.Detour
